import BerStream

/-! A contextual simulation. The cells may differ internally. Each is
closed, never exposes a lambda and agrees on top success. The extra
predicate O allows a second observation on cells. -/
namespace TLCA18.Ber
open Interaction T Realizer Index

structure Cell (O : T → Prop) (p q : T) : Prop where
  lc : p.Closed
  rc : q.Closed
  left : ¬ CanLam p
  right : ¬ CanLam q
  top : Top p ↔ Top q
  obs : O p ↔ O q

structure Tape (A B : Nat → T) : Prop where
  closed : ∀ i, (A i).Closed
  app : ∀ i, ∃ p q, A i = p ⬝ q
  step : ∀ i, Hs (A i) (dual (B i) (A (i+1)))

inductive Sync (O : T → Prop) : T → T → Prop where
  | var (i) : Sync O (.var i) (.var i)
  | lam {p q} : Sync O p q → Sync O (.lam p) (.lam q)
  | app {p q u v} : Sync O p q → Sync O u v → Sync O (p ⬝ u) (q ⬝ v)
  | atom {p q} : Cell O p q → Sync O p q
  | delay {p q u v} : Hs p u → Hs q v → Sync O u v → Sync O p q
  | tape {A B C D} : Tape A B → Tape C D → (∀ i, Cell O (B i) (D i)) →
      ∀ n, Sync O (A n) (C n)

variable {O : T → Prop} {p q u v r : T}

theorem Cell.symm (h : Cell O p q) : Cell O q p :=
  ⟨h.rc,h.lc,h.right,h.left,h.top.symm,h.obs.symm⟩

theorem Sync.symm (h : Sync O p q) : Sync O q p := by
  induction h with
  | var i => exact .var i
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r
  | atom k => exact .atom k.symm
  | delay a b _ ih => exact .delay b a ih
  | tape a b k n => exact .tape b a (fun i => (k i).symm) n

theorem Sync.refl (p : T) : Sync O p p := by
  induction p with
  | var i => exact .var i
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r

theorem Sync.ren (h : Sync O p q) (ρ) : Sync O (p.ren ρ) (q.ren ρ) := by
  induction h generalizing ρ with
  | var => exact .var _
  | lam _ ih => exact .lam (ih _)
  | app _ _ l r => exact .app (l _) (r _)
  | atom k => rw [k.lc.ren,k.rc.ren]; exact .atom k
  | delay a b _ ih => exact .delay (a.ren ρ) (b.ren ρ) (ih ρ)
  | tape a b k n => rw [(a.closed n).ren,(b.closed n).ren]; exact .tape a b k n

theorem Sync.sub (h : Sync O p q) {σ τ} (d : ∀ i, Sync O (σ i) (τ i)) :
    Sync O (p.sub σ) (q.sub τ) := by
  induction h generalizing σ τ with
  | var => exact d _
  | lam _ ih =>
    apply Sync.lam
    apply ih (σ := up σ) (τ := up τ)
    rintro (_|i)
    · exact .var _
    · exact (d i).ren _
  | app _ _ l r => exact .app (l d) (r d)
  | atom k => rw [k.lc.sub,k.rc.sub]; exact .atom k
  | delay a b _ ih => exact .delay (a.sub σ) (b.sub τ) (ih d)
  | tape a b k n => rw [(a.closed n).sub,(b.closed n).sub]; exact .tape a b k n

theorem Sync.inst (h : Sync O p q) (k : Sync O u v) : Sync O (p.inst u) (q.inst v) :=
  h.sub (σ := ext u T.var) (τ := ext v T.var) (by rintro (_|i); exact k; exact .var i)

theorem Sync.fill (h : Sync O p q) (C : Context) (ρ) :
    Sync O (C.fill p ρ) (C.fill q ρ) := by
  induction C generalizing ρ with
  | hole => exact h.ren ρ
  | bind _ _ ih => exact .lam (ih _)
  | left _ _ ih => exact .app (ih _) (.refl _)
  | right _ _ ih => exact .app (.refl _) (ih _)

theorem Sync.expose (h : Sync O (.lam p) q) : ∃ b, Hs q (.lam b) ∧ Sync O p b := by
  generalize e : T.lam p = r at h
  induction h generalizing p with
  | var | app => cases e
  | lam k => cases e; exact ⟨_,.refl,k⟩
  | atom k => exact (k.left ⟨p,by rw [← e]; exact .refl⟩).elim
  | delay a b _ ih =>
    subst_vars
    cases a with
    | refl =>
      obtain ⟨_,d,j⟩ := ih rfl
      exact ⟨_,b.trans d,j⟩
    | step g _ => cases g
  | tape a _ _ i =>
    obtain ⟨_,_,d⟩ := a.app i
    cases e.trans d

def Stable (O : T → Prop) := ∀ {t u}, Hs t u → (O t ↔ O u)

theorem Sync.step (s : Stable O) (h : Sync O p q) (d : H p u) : Sync O u q := by
  induction h generalizing u with
  | var | lam => cases d
  | app a b l _ =>
    cases d with
    | root =>
      obtain ⟨_,e,k⟩ := a.expose
      exact .delay .refl ((e.left _).trans H.root.hs) (k.inst b)
    | left g => exact .app (l g) b
  | atom k =>
    exact .atom ⟨d.closed k.lc,k.rc,fun x => k.left (CanLam.back d.red x),k.right,
      (top_red d.red).symm.trans k.top,(s d.hs).symm.trans k.obs⟩
  | delay a b k ih =>
    cases a with
    | refl => exact .delay .refl b (ih d)
    | step g a => cases d.det g; exact .delay a b k
  | tape a b k i =>
    have head := a.step i
    generalize e : dual _ _ = t at head
    cases head with
    | refl => rw [← e] at d; cases d
    | step g v =>
      cases d.det g
      rw [← e] at v
      exact .delay v (b.step i) (.lam (.app (.app (.var 0) (.atom (k i))) (.tape a b k (i+1))))

theorem Sync.steps (s : Stable O) (h : Sync O p q) (d : Hs p u) : Sync O u q := by
  induction d with
  | refl => exact h
  | step g _ ih => exact ih (h.step s g)

theorem Sync.can (s : Stable O) (h : Sync O p q) : CanLam p → CanLam q := by
  rintro ⟨_,r⟩
  obtain ⟨_,d,_⟩ := r.head_lam
  obtain ⟨_,v,_⟩ := (h.steps s d).expose
  exact ⟨_,v.red⟩

theorem Sync.form (s : Stable O) (h : Sync O p q) (e : TopForm p) : Top q := by
  induction h with
  | var | lam => exact ⟨_,.refl,trivial⟩
  | app a _ => exact ⟨_,.refl,fun c => e (a.symm.can s c)⟩
  | atom k => exact k.top.mp ⟨_,.refl,e⟩
  | delay a b _ ih => exact (top_red b.red).mpr (ih (e.preserve a.red))
  | tape _ b _ i => exact ⟨_,(b.step i).red,trivial⟩

theorem Sync.top (s : Stable O) (h : Sync O p q) : Top p ↔ Top q := by
  constructor
  · intro a
    obtain ⟨_,r,k⟩ := topHead.mp a
    exact (h.steps s r).form s k
  · intro a
    obtain ⟨_,r,k⟩ := topHead.mp a
    exact (h.symm.steps s r).form s k

theorem topStable : Stable Top := fun d => top_red d.red

theorem Sync.context (s : Stable O) (h : Sync O p q) : NamedEquiv Top p q :=
  (named_equiv .top).mpr (fun C => (h.fill C id).top s)

def tails : Nat → Context
  | 0 => .hole
  | i+1 => .left (tails i) sndK

def selectRow (i : Nat) := Context.left (tails i) fstK

variable {A B C D : Nat → T}

theorem Tape.select (a : Tape A B) (b : ∀ i, (B i).Closed) (i : Nat) :
    Hs ((selectRow i).fill (A 0) id) (B i) := by
  have t (n) : Hs ((tails n).fill (A 0) id) (A n) := by
    induction n with
    | zero => simp [tails,Context.fill]; exact .refl
    | succ n ih =>
      exact (Hs.left (ih.trans (a.step n)) sndK).trans
        ((dualRun (b n) (a.closed _) _).trans (sndRun _ _))
  exact (Hs.left ((t i).trans (a.step i)) fstK).trans
    ((dualRun (b i) (a.closed _) _).trans (fstRun (b i) _))

theorem Tape.read (s : Stable O) (a : Tape A B) (b : ∀ i, (B i).Closed)
    (c : Tape C D) (d : ∀ i, (D i).Closed)
    (eq : EquivAt O (A 0) (C 0)) (i : Nat) : O (B i) ↔ O (D i) :=
  (s (a.select b i)).symm.trans ((eq (selectRow i)).trans (s (c.select d i)))

theorem streamTape {g s} (a : T.Closed g) (b : T.Closed s) (u : holds Nat.succ s) :
    Tape (stream g s) (fun i => g ⬝ tick s i) :=
  ⟨streamClosed a b u,fun _ => ⟨_,_,rfl⟩,streamStep a b u⟩

theorem constantTape (h : p.Closed) : Tape (fun _ => constant p) (fun _ => p) :=
  ⟨fun _ => constantClosed h,fun _ => ⟨_,_,rfl⟩,fun _ => constantStep h⟩

theorem sourceTop {f s : T} {F : Nat → Levels.Input}
    (a : f.Closed) (d : holds (signals F) f) (b : s.Closed)
    (u : holds Nat.succ s) (e) :
    NamedEquiv Top (source f s e) reference ↔ Levels.TrueRows (F e) := by
  have y := genClosed (a.app (Coding.churchClosed e)) b
  have c := streamTape y b u
  have k := constantTape fixedClosed
  have cl (i) := y.app (ticks b u i).1
  have fix : Top fixedRow := ⟨_,.refl,loop_root.noLam⟩
  constructor
  · intro h i
    have z := c.read topStable cl k (fun _ => fixedClosed) ((named_equiv .top).mp h) i
    exact Classical.byContradiction fun bad => root_iff.mp ((atRow a d b u e i).2 bad) (z.mpr fix)
  · intro h
    apply Sync.context topStable
    apply Sync.tape c k _ 0
    intro i
    obtain ⟨t,r,j⟩ := (atRow a d b u e i).1 (h i)
    have eq : Top (gen (f ⬝ Coding.church e) s ⬝ tick s i) ↔ Top fixedRow :=
      ⟨fun _ => fix,fun _ => ⟨_,j.red,r.noLam⟩⟩
    exact ⟨cl i,fixedClosed,fun x => app_not_lam r.noLam (CanLam.forward j.red x),
      app_not_lam loop_root.noLam,eq,eq⟩

/-- A closed control. Tree inequality by itself does not imply separation. -/
theorem strictlyDifferent : NamedEquiv Top fixedRow (loop ⬝ fstK) ∧
    ¬ Same fixedRow (loop ⬝ fstK) := by
  have k : fstK.Closed := by simp [fstK,Closed,Scoped]
  have h : Top fixedRow ↔ Top (loop ⬝ fstK) :=
    ⟨fun _ => ⟨_,.refl,loop_root.noLam⟩,fun _ => ⟨_,.refl,loop_root.noLam⟩⟩
  refine ⟨Sync.context topStable (.atom ⟨fixedClosed,loop_closed.app k,
    app_not_lam loop_root.noLam,app_not_lam loop_root.noLam,h,h⟩),fun m => ?_⟩
  have z := ((sameApp loop_root.noLam loop_root.noLam).mp m).2 [0] 0
  simp [ident,fstK,lambdaLabel,variableLabel] at z

end TLCA18.Ber
