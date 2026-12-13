import Branches
import Coding

/-! A single decidable parameter with no uniform finite edit bound. -/
namespace TLCA18.Hierarchy
open Interaction T Universal Classification Sites Branches Complexity

variable {A B p q l r u v w y z t : T} {n m k i : Nat} {X : T → Prop}
  {d : Levels.Tests}

/-- Count all literal successes. Syntactic positions outside the indicated
    branches are ignored. -/
def score (flag : T → Bool) : T → Nat
  | .lam (.app (.app (.app (.var 0) a) b) _) => score flag a + score flag b
  | .app (.lam (.lam (.app a y))) (.lam (.lam (.app b z))) =>
    if decide (cell y z = .app (.lam (.lam (.app a y))) (.lam (.lam (.app b z)))) &&
       decide (width z = 0) && flag z then 1 else 0
  | _ => 0

variable {flag : T → Bool}

theorem scoreCell : score flag (cell y z) = if width z = 0 ∧ flag z = true then 1 else 0 := by
  simp [score,cell,D,fork]

theorem scoreNode :
    score flag (fork l r y) = score flag l + score flag r := by
  rw [fork,score]

theorem lower (h : Has (fun z => flag z = true) n t) : n ≤ score flag t := by
  induction h with
  | skip => exact Nat.zero_le _
  | leaf c g => simp [scoreCell,Nat.eq_zero_of_le_zero (width_le c),g]
  | node _ _ a b => rw [scoreNode]; exact Nat.add_le_add a b

theorem upper (t : T) (k : Nat) (b : k ≤ score flag t) : Has (fun z => flag z = true) k t := by
  by_cases zero : k = 0
  · subst k; exact .skip _
  unfold score at b
  split at b
  · rename_i a c y
    let i := min k (score flag a)
    have e : k = i + (k-i) := by dsimp [i]; omega
    rw [e]
    exact .node (upper a i (Nat.min_le_right _ _)) (upper c (k-i) (by dsimp [i]; omega))
  · split at b
    · rename_i e
      simp only [Bool.and_eq_true,decide_eq_true_eq] at e
      rw [← e.1.1,show k = 1 by omega]
      exact .leaf (scope_width (Nat.le_of_eq e.1.2)) e.2
    · omega
  · omega
termination_by t

theorem countTest : Has (fun z => flag z = true) n t ↔ decide (n ≤ score flag t) = true :=
  ⟨fun h => decide_eq_true (lower h),fun h => upper t n (of_decide_eq_true h)⟩

/-- Stage, then two closed payloads. -/
def data (k : Nat) (p q : T) := pair (clock k) (pair p q)

def check (out : Levels.Table) (i : Nat) : T → Bool
  | .lam (.app (.app (.var 0) c) (.lam (.app (.app (.var 0) p) q))) =>
    decide (c = clock (ticks c) ∧ width p = 0 ∧ width q = 0) &&
      (List.range (ticks c+1)).any (out i p q)
  | _ => false

def test (d : Levels.Tests) (i : Nat) (z : T) := check d.out i z = true

theorem hitData : test d i (data k p q) ↔
    p.Closed ∧ q.Closed ∧ ∃ j, j ≤ k ∧ d.out i p q j = true := by
  have h (z : T) : width z = 0 ↔ z.Closed :=
    ⟨fun a => scope_width (Nat.le_of_eq a),fun a => Nat.eq_zero_of_le_zero (width_le a)⟩
  simp [test,check,data,pair,readTicks,List.any_eq_true,Nat.lt_succ_iff,h,and_assoc]

theorem parse (h : test d i z) : ∃ k p q, z = data k p q := by
  unfold test check at h
  split at h
  · rename_i c p q
    obtain ⟨g,_⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨ticks c,p,q,by rw [data,← (of_decide_eq_true g).1]; rfl⟩
  · contradiction

theorem dataClosed (a : p.Closed) (b : q.Closed) : (data k p q).Closed :=
  pairClosed (pad_closed beast_closed _) (pairClosed a b)

theorem splitData (h : Red (data k p q) z) :
    ∃ j u v, z = data j u v ∧ Red p u ∧ Red q v := by
  obtain ⟨_,_,rfl,c,g⟩ := unpair h
  obtain ⟨_,_,rfl,a,b⟩ := unpair g
  obtain ⟨_,_,rfl⟩ := clockRed c
  exact ⟨_,_,_,rfl,a,b⟩

theorem reach (a : p.Closed) (b : q.Closed) :
    Reaches (test d i) (data k p q) ↔ d.rel i p q := by
  constructor
  · rintro ⟨_,g,h⟩
    obtain ⟨_,_,_,rfl,c,e⟩ := splitData g
    obtain ⟨_,_,_,_,m⟩ := hitData.mp h
    exact d.chain (d.beta c.eqv) (d.chain (d.reads.mpr ⟨_,m⟩) (d.beta e.eqv.symm))
  · intro h
    obtain ⟨j,g⟩ := d.reads.mp h
    exact ⟨_,pairRed (advance (Nat.le_max_left k j)) .refl,
      hitData.mpr ⟨a,b,j,Nat.le_max_right k j,g⟩⟩

theorem returning (d : Levels.Tests) (i : Nat) : Returns (test d i) := by
  intro p q h r
  obtain ⟨_,_,_,rfl⟩ := parse h
  obtain ⟨a,b,_⟩ := hitData.mp h
  obtain ⟨_,_,_,rfl,c,e⟩ := splitData r
  exact (reach (c.closed a) (e.closed b)).mpr
    (d.chain (d.beta c.eqv.symm) (d.chain ((reach a b).mp ⟨_,.refl,h⟩) (d.beta e.eqv)))

/-! At a level identifying the guarded terms, even an edit at every
    selected occurrence preserves all successes up to reachability. -/

theorem scoping (h : Trace A B p q) (c : p.Scoped n) : q.Scoped n := by
  induction h generalizing n with
  | var => exact c
  | lam _ ih => exact ih c
  | app _ _ l r => exact ⟨l c.1,r c.2⟩
  | mark _ b _ t => exact (loop_closed.app (t.closed b)).scoped _

theorem pairTrace (h : Trace A B (pair p q) t) :
    ∃ u v, t = pair u v ∧ Trace A B p u ∧ Trace A B q v := by
  cases h with
  | lam g =>
    obtain ⟨_,_,rfl,s,b⟩ := Levels.parts g (by intro h; cases h)
    obtain ⟨_,_,rfl,z,a⟩ := Levels.parts s (by intro h; cases h)
    cases z
    exact ⟨_,_,rfl,a,b⟩

theorem consistent (a : d.rel i (loop ⬝ A) (loop ⬝ B))
    (g : Trace A B p q) (x : test d i p) : Reaches (test d i) q := by
  obtain ⟨_,_,_,rfl⟩ := parse x
  obtain ⟨l,r,_⟩ := hitData.mp x
  obtain ⟨_,_,rfl,c,t⟩ := pairTrace g
  obtain ⟨_,_,rfl,u,v⟩ := pairTrace t
  rw [Levels.sameClock c]
  have h := (reach l r).mp ⟨_,.refl,x⟩
  exact (reach (scoping u l) (scoping v r)).mpr
    (d.chain (d.sym (Levels.traced a u)) (d.chain h (Levels.traced a v)))

theorem forkTrace (h : Trace A B (fork l r y) t) :
    ∃ u v w, t = fork u v w ∧ Trace A B l u ∧ Trace A B r v ∧ Trace A B y w := by
  cases h with
  | lam g =>
    obtain ⟨_,_,rfl,s,c⟩ := Levels.parts g (by intro h; cases h)
    obtain ⟨_,_,rfl,s,b⟩ := Levels.parts s (by intro h; cases h)
    obtain ⟨_,_,rfl,z,a⟩ := Levels.parts s (by intro h; cases h)
    cases z
    exact ⟨_,_,_,rfl,a,b,c⟩

theorem dTrace (h : Trace A B (D z) t) : ∃ v, t = D v ∧ Trace A B z v := by
  cases h with
  | lam g =>
    obtain ⟨_,_,_,rfl,l,r,c⟩ := forkTrace g
    have nf : Normal xx := .app (.var _) (.var _) (.var _)
    rw [Levels.still l nf,Levels.still r nf]
    exact ⟨_,rfl,c⟩

theorem preserve (a : d.rel i (loop ⬝ A) (loop ⬝ B))
    (x : Has (test d i) n p) (g : Trace A B p q) :
    Has (Reaches (test d i)) n q := by
  induction x generalizing q with
  | skip => exact .skip _
  | leaf c h =>
    obtain ⟨_,_,rfl,l,r⟩ := Levels.parts g (by intro h; cases h)
    obtain ⟨_,rfl,_⟩ := dTrace l
    obtain ⟨_,rfl,e⟩ := dTrace r
    exact .leaf (scoping e c) (consistent a e h)
  | node _ _ l r =>
    obtain ⟨_,_,_,rfl,u,v,_⟩ := forkTrace g
    exact .node (l u) (r v)

/-- A single syntactic test. The threshold at tag i is i+1. -/
def decideMember (out : Levels.Table) : T → Bool
  | .app (.var i) p => decide (i+1 ≤ score (check out i) p)
  | _ => false

def big (d : Levels.Tests) (t : T) := decideMember d.out t = true

theorem tag : big d (.var i ⬝ p) ↔ Has (test d i) (i+1) p := countTest.symm

theorem read (x : big d t) : ∃ i p, t = .var i ⬝ p ∧ Has (test d i) (i+1) p := by
  unfold big decideMember at x
  split at x
  · exact ⟨_,_,rfl,countTest.mpr x⟩
  · contradiction

theorem marked : Reaches (big d) (.var i ⬝ p) ↔ Reaches (Has (test d i) (i+1)) p := by
  constructor
  · rintro ⟨_,r,x⟩
    obtain ⟨_,rfl,h⟩ := r.var_app_inv
    exact ⟨_,h,tag.mp x⟩
  · rintro ⟨_,r,x⟩
    exact ⟨_,r.right _,tag.mpr x⟩

theorem back (d : Levels.Tests) : Returns (big d) := by
  intro p q x h
  obtain ⟨_,_,rfl,a⟩ := read x
  obtain ⟨_,rfl,t⟩ := h.var_app_inv
  exact marked.mpr (Branches.returns (returning _ _) (Nat.zero_lt_succ _) a t)

theorem recovers (d : Levels.Tests) : Recovers (big d) := by
  refine (classify _).mpr ⟨back d,?_⟩
  intro A B a b ne
  obtain ⟨i,e⟩ := d.detect ne
  obtain ⟨k,h⟩ := d.reads.mp (d.beta (i := i) (.refl A))
  have x : test d i (data k A A) := hitData.mpr ⟨a,a,k,Nat.le_refl _,h⟩
  have g : Cuts A B 1 (data k A A) (data k A B) :=
    .lam (.app (.keep _) (.lam (.app (.keep _) (.cut .refl))))
  have miss : ¬ Reaches (test d i) (data k A B) := fun r => e ((reach a b).mp r)
  exact .inl ⟨_,_,tag.mpr (ready (dataClosed a a) x i),
    .app (.refl _) (erase (change g i)),fun r =>
      emptyRow (dataClosed a b) miss i (marked.mp r)⟩

theorem safe (a : A.Closed) (b : B.Closed)
    (h : ∀ i, i < n → d.rel i (loop ⬝ A) (loop ⬝ B)) :
    ¬ Escape (big d) n (loop ⬝ A) (loop ⬝ B) := by
  rintro ⟨_,_,_,x,e,le,miss⟩
  obtain ⟨i,_,rfl,g⟩ := read x
  obtain ⟨_,_,_,k,rfl,rfl,j,c⟩ := splitApp e (by intro h; cases h)
  cases j with
  | cut r => obtain ⟨_,t⟩ := notAt r; cases t
  | keep =>
    apply miss
    apply marked.mpr
    by_cases low : i < n
    · exact restore (preserve (h i low) g (guarded a b (erase c))) (Nat.zero_lt_succ _) _
    · exact restore (survive g c (by omega)) (Nat.zero_lt_succ _) _

theorem unbounded (d : Levels.Tests) : Recovers (big d) ∧ ∀ n, ¬ Enough (big d) n := by
  refine ⟨recovers d,fun n h => ?_⟩
  obtain ⟨A,B,a,b,ne,m⟩ := d.miss n
  exact (h (loop_closed.app a) (loop_closed.app b) (ne ∘ unloop)).elim
    (safe a b m) (safe b a (fun i l => d.sym (m i l)))

def explicit (t : T) :=
  decideMember (Diagonal.out (Diagonal.run Coding.quoteData t))

theorem effective {t} (h : Coding.Represents t) :
    Recovers (fun p => explicit t p = true) ∧
      ∀ n, ¬ Enough (fun p => explicit t p = true) n := by
  have s : Diagonal.Signals (Diagonal.run Coding.quoteData t) := fun l =>
    (Labels.numeralNormal 1).target.trans ((h.2 _).trans (Coding.searchCode t l))
  exact unbounded (Diagonal.tests s (fun _ => h.1.app (Coding.churchClosed _)))

theorem finiteTest (k : Nat) (p : T) :
    Has twins (k+1) p ↔ decide (k+1 ≤ score (accepts id) p) = true :=
  countTest

end TLCA18.Hierarchy
