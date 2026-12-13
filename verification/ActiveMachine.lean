import ActiveStack
import RealPR

/-! The two numerals direct Church iteration. An extra abstraction
pops one argument. Applying the continuation to I pushes one. -/
namespace TLCA18.Ber
open Interaction T Realizer Coding Index

def addI := lam (.var 0 ⬝ ident)
theorem addClosed : addI.Closed := ⟨Nat.zero_lt_succ _,idClosed.scoped 1⟩
theorem popClosed : fstK.Closed := by simp [fstK,Closed,Scoped]

/-- A Church numeral may be tested against any model. Use its parameter
to count stack operations on the given closed continuation. -/
private abbrev pushModel (t : T) : Model Nat where
  holds n q := ∀ j, Hs (stack q j) (stack t (n+j))
  back r h := fun j => (stackRun r j).trans (h j)

private abbrev popModel (t : T) (k : Nat) : Model Nat where
  holds n q := ∀ j, Hs (stack q (n+j)) (stack t (k+j))
  back r h := fun j => (stackRun r _).trans (h j)

variable {t p q f g s x k : T} {a b : Nat}

private theorem count (n : Nat) : foldN n Nat.succ 0 = n := by
  induction n with
  | zero => rfl
  | succ _ h => exact congrArg Nat.succ h

theorem pushRun (h : holds a p) (c : t.Closed) (j : Nat) :
    Hs (stack (p ⬝ addI ⬝ t) j) (stack t (a+j)) := by
  have step : @holds (Nat → Nat) (@arrow Nat Nat (pushModel t) (pushModel t))
      Nat.succ addI := by
    intro i u _ v n
    have e : Hs (addI ⬝ u) (u ⬝ ident) := H.root.hs
    refine (stackRun e n).trans ?_
    have w := v (n+1)
    rw [show i+(n+1) = i.succ+n by omega] at w
    rw [show n+1 = 1+n by omega,stackAdd] at w
    exact w
  have z : @holds Nat (pushModel t) 0 t := fun n => by
    change Hs (stack t n) (stack t (0+n))
    rw [Nat.zero_add]; exact .refl
  have d := @h Nat (pushModel t) Nat.succ addI 0 t addClosed step c z
  rw [count] at d
  exact d j

theorem popRun (h : holds a p) (v : holds b q) (c : q.Closed) (e : t.Closed) (j : Nat) :
    Hs (stack (p ⬝ fstK ⬝ (q ⬝ addI ⬝ t)) (a+j)) (stack t (b+j)) := by
  have step : @holds (Nat → Nat) (@arrow Nat Nat (popModel t b) (popModel t b))
      Nat.succ fstK := by
    intro i w u r n
    change Hs (stack (fstK ⬝ w) (i.succ+n)) _
    rw [show i.succ+n = 1+(i+n) by omega,stackAdd]
    exact (stackRun (fstRun u ident) (i+n)).trans (r n)
  have z : @holds Nat (popModel t b) 0 (q ⬝ addI ⬝ t) := fun n => by
    change Hs (stack (q ⬝ addI ⬝ t) (0+n)) _
    rw [Nat.zero_add]; exact pushRun v e n
  have d := @h Nat (popModel t b) Nat.succ fstK 0 (q ⬝ addI ⬝ t) popClosed step
    ((c.app addClosed).app e) z
  rw [count] at d
  exact d j

def driver (f g s : T) :=
  lam (lam (lam (f ⬝ .var 1 ⬝ .var 0 ⬝ fstK ⬝
    (g ⬝ .var 1 ⬝ .var 0 ⬝ addI ⬝ (.var 2 ⬝ .var 2 ⬝ .var 1 ⬝ (s ⬝ .var 0))))))

def machine (f g s x k : T) := driver f g s ⬝ driver f g s ⬝ x ⬝ k

theorem driverClosed (a : f.Closed) (b : g.Closed) (c : s.Closed) :
    (driver f g s).Closed := by
  have u := a.scoped 3
  have v := b.scoped 3
  have w := c.scoped 3
  have i := addClosed.scoped 3
  have y := popClosed.scoped 3
  simp [driver,Closed,Scoped,u,v,w,i,y]

theorem machineClosed (a : f.Closed) (b : g.Closed) (c : s.Closed)
    (u : x.Closed) (v : k.Closed) : (machine f g s x k).Closed :=
  let z := driverClosed a b c
  ((z.app z).app u).app v

theorem machineStep (a : f.Closed) (b : g.Closed) (c : s.Closed)
    (u : x.Closed) (k : T) :
    ∃ t, Hs (machine f g s x k) (lam t ⬝ k) ∧
    t.inst k = f ⬝ x ⬝ k ⬝ fstK ⬝ (g ⬝ x ⬝ k ⬝ addI ⬝ machine f g s x (s ⬝ k)) := by
  have w := driverClosed a b c
  refine ⟨_,.step (.left (.left .root)) (.step (.left .root) .refl),?_⟩
  simp only [inst,T.sub,up,ext,T.ren,a.sub,b.sub,c.sub,u.sub,u.ren,w.ren,w.sub,
    addClosed.sub,popClosed.sub]
  rfl

def down (d : Nat → Nat) (n : Nat) := d n - d (n+1)
def rise (d : Nat → Nat) (n : Nat) := d (n+1) - d n

theorem moving {d : Nat → Nat} (a : f.Closed) (b : g.Closed) (c : s.Closed)
    (u : x.Closed) (v : holds Nat.succ s) (l : holds (down d) (f ⬝ x))
    (r : holds (rise d) (g ⬝ x)) : Moves (fun n => machine f g s x (tick s n)) d := by
  intro n
  obtain ⟨y,z⟩ := ticks c v n
  obtain ⟨t,e,o⟩ := machineStep a b c u (tick s n)
  refine ⟨t,_,e,fun j m k => ?_⟩
  rw [o]
  have run := popRun (l y z) (r y z) ((b.app u).app y)
    (machineClosed a b c u (c.app y)) (min (d n) (d (n+1))-j)
  rw [show down d n + (min (d n) (d (n+1))-j) = d n-j by unfold down; omega,
      show rise d n + (min (d n) (d (n+1))-j) = d (n+1)-j by unfold rise; omega] at run
  exact run

theorem downP {F : Matrix₄} (h : TablePR F) :
    P (fun z : Three => down (depth (F z.1 z.2.1)) z.2.2) :=
  (depthP h).minus ((depthP h).comp
    (P.self.fst.mk (P.self.snd.fst.mk (P.self.snd.snd.plus (P.const 1)))))

theorem riseP {F : Matrix₄} (h : TablePR F) :
    P (fun z : Three => rise (depth (F z.1 z.2.1)) z.2.2) :=
  ((depthP h).comp
    (P.self.fst.mk (P.self.snd.fst.mk (P.self.snd.snd.plus (P.const 1))))).minus (depthP h)

def start (f g s : T) := lam (machine f g s (.var 0) (church 0) ⬝ ident)
def build (f g s : T) (e : Nat) := start (f ⬝ church e) (g ⬝ church e) s
def series (f g s : T) (e : Nat) := stream (build f g s e) s 0

theorem startClosed (a : f.Closed) (b : g.Closed) (c : s.Closed) :
    (start f g s).Closed :=
  let w := (driverClosed a b c).scoped 1
  ⟨⟨⟨⟨w,w⟩,Nat.zero_lt_succ _⟩,(churchClosed 0).scoped 1⟩,idClosed.scoped 1⟩

theorem startStep (a : f.Closed) (b : g.Closed) (c : s.Closed) (x : T) :
    Hs (start f g s ⬝ x) (machine f g s x (church 0) ⬝ ident) := by
  refine .step .root ?_
  simp only [machine,inst,sub_app,sub_var,ext,(driverClosed a b c).sub,
    (churchClosed 0).sub,idClosed.sub]
  exact .refl

theorem seriesP (f g s : T) : P (series f g s) := by
  have tag (t) := (((P.const t).app churchP).app (P.const (T.var 1))).app (P.const (T.var 0))
  have run : P (fun e => driver (f ⬝ church e) (g ⬝ church e) s) :=
    (((tag f).app (P.const fstK)).app
      (((tag g).app (P.const addI)).app (P.const _))).lam.lam.lam
  have m : P (build f g s) :=
    ((((run.app run).app (P.const _)).app (P.const _)).app (P.const _)).lam
  have z : P (fun e => emit (build f g s e) s) :=
    (((P.const _).app (m.app (P.const _))).app (P.const _)).lam.lam.lam
  exact (z.app z).app (P.const _)

def good (f : Levels.Input) := ∃ j, ∀ k, ∃ l, f j k l = true

theorem activeRow {F : Matrix₄} (a : f.Closed) (b : g.Closed) (c : s.Closed)
    (u : holds Nat.succ s)
    (m : holds (fun e i => down (depth (F e i))) f)
    (r : holds (fun e i => rise (depth (F e i))) g) (e i) :
    let t := build f g s e ⬝ tick s i
    Top t ∧ ¬ CanLam t ∧ ∀ X, X ident → (SA X t ↔ good (F e i)) := by
  obtain ⟨v,w⟩ := ticks c u i
  have y := churchClosed e
  have run := moving (d := depth (F e i)) (a.app y) (b.app y) c v u
    (m y (numeral e) v w) (r y (numeral e) v w)
  have eq : depth (F e i) 0 = 1 := by
    unfold depth
    split <;> rfl
  have entry : Hs (build f g s e ⬝ tick s i)
      (stack (machine (f ⬝ church e) (g ⬝ church e) s (tick s i) (tick s 0))
        (depth (F e i) 0)) := by
    rw [eq]
    exact startStep (a.app y) (b.app y) c _
  obtain ⟨h,z⟩ := run.visible (positive _)
  exact ⟨(top_red entry.red).mpr h,fun j => z (CanLam.forward entry.red j),
    fun _ x => (sa_head entry).trans ((run.active x).trans (depth_iff _))⟩

end TLCA18.Ber
