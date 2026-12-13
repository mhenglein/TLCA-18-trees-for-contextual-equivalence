import IndexTheorem

/-! Compare numerical graph certificates with the classical closure rules
for partial recursive functions. Missing earlier tests block minimization. -/
namespace TLCA18.Index.Kleene

abbrev Graph := Nat → Nat → Prop

def value (f : Nat → Nat) : Graph := fun x y => f x = y

def iterate (f g : Graph) (a : Nat) : Nat → Nat → Prop
  | 0, y => f a y
  | i+1, y => ∃ z, iterate f g a i z ∧ g (pair a (pair i z)) y

def minimum (f : Graph) : Graph := fun x k =>
  f (pair x k) 0 ∧ ∀ i, i < k → ∃ z, f (pair x i) (z+1)

/-- Paired unary partial recursion, starting with all primitive recursive maps. -/
inductive Partial : Graph → Prop where
  | basic {f} : PR f → Partial (value f)
  | both {f g} : Partial f → Partial g → Partial (fun x y => f x (L y) ∧ g x (R y))
  | comp {f g} : Partial f → Partial g → Partial (fun x y => ∃ z, g x z ∧ f z y)
  | prec {f g} : Partial f → Partial g → Partial (fun x y => iterate f g (L x) (R x) y)
  | mu {f} : Partial f → Partial (minimum f)

theorem single {f} (h : Partial f) : SingleValued f := by
  induction h with
  | basic _ => exact fun _ _ _ a b => a.symm.trans b
  | both _ _ u v =>
    intro x y z a b
    have e : pair (L y) (R y) = pair (L z) (R z) := by rw [u x _ _ a.1 b.1, v x _ _ a.2 b.2]
    simpa only [join] using e
  | comp _ _ u v =>
    rintro x y z ⟨p,a,b⟩ ⟨q,c,d⟩
    cases v x p q a c
    exact u p y z b d
  | prec h k u v =>
    intro x y z
    dsimp only
    generalize R x = n
    induction n generalizing y z with
    | zero => exact u _ y z
    | succ n ih =>
      rintro ⟨p,a,b⟩ ⟨q,c,d⟩
      cases ih p q a c
      exact v _ _ _ b d
  | @mu f _ u =>
    intro x y z a b
    have stop {i j} (first : minimum f x i) (second : minimum f x j)
        (r : i < j) : False := by
      obtain ⟨s,k⟩ := second.2 i r
      exact Nat.zero_ne_add_one _ (u _ _ _ first.1 k)
    exact Nat.le_antisymm (Nat.le_of_not_gt (stop b a)) (Nat.le_of_not_gt (stop a b))

variable {α : Type} [Enc α]

private def Cert (q : α → Prop) :=
  ∃ r : α × Nat → Bool, P r ∧ ∀ x, q x ↔ ∃ s, r (x,s) = true

private theorem eqCert {a b : α → Nat} (h : P a) (k : P b) :
    Cert (fun x => a x = b x) :=
  ⟨_, (h.comp P.self.fst).test (k.comp P.self.fst), fun x => by simp⟩

private theorem Cert.and {q r : α → Prop} (h : Cert q) (k : Cert r) :
    Cert (fun x => q x ∧ r x) := by
  obtain ⟨f,a,u⟩ := h
  obtain ⟨g,b,v⟩ := k
  refine ⟨_,(a.comp (P.self.fst.mk P.self.snd.leftN)).conj
    (b.comp (P.self.fst.mk P.self.snd.rightN)),fun x => ?_⟩
  simp only [u,v,Bool.and_eq_true]
  exact ⟨fun ⟨⟨i,c⟩,⟨j,d⟩⟩ => ⟨pair i j,by simp [c,d]⟩,fun ⟨_,c,d⟩ => ⟨⟨_,c⟩,⟨_,d⟩⟩⟩

private theorem someCert {q : α → Nat → Prop} (h : Cert (fun p : α × Nat => q p.1 p.2)) :
    Cert (fun x => ∃ i, q x i) := by
  obtain ⟨f,a,u⟩ := h
  refine ⟨_,a.comp ((P.self.fst.mk P.self.snd.leftN).mk P.self.snd.rightN),fun x => ?_⟩
  constructor
  · rintro ⟨i,d⟩
    obtain ⟨j,v⟩ := (u (x,i)).mp d
    exact ⟨pair i j,by simpa only [left,right] using v⟩
  · rintro ⟨i,d⟩
    exact ⟨L i,(u (x,L i)).mpr ⟨R i,d⟩⟩

private def cell (t i : Nat) := L (skip t i)

private theorem tailCell (a t i : Nat) : cell (pair a t) (i+1) = cell t i := by
  have s : skip (pair a t) (i+1) = skip t i := by
    induction i with
    | zero => simp [skip]
    | succ i h => exact congrArg R h
  exact congrArg L s

private theorem collect (n : Nat) (q : Nat → Nat → Prop) (h : ∀ i, i < n → ∃ s, q i s) :
    ∃ t, ∀ i, i < n → q i (cell t i) := by
  induction n generalizing q with
  | zero => exact ⟨0,fun i r => False.elim (Nat.not_lt_zero i r)⟩
  | succ n ih =>
    obtain ⟨s,a⟩ := h 0 (Nat.zero_lt_succ _)
    obtain ⟨t,b⟩ := ih (fun i => q (i+1)) (fun i r => h (i+1) (Nat.succ_lt_succ r))
    refine ⟨pair s t,fun i r => ?_⟩
    cases i with
    | zero => simpa [cell,skip] using a
    | succ i => rw [tailCell]; exact b i (Nat.lt_of_succ_lt_succ r)

private theorem bounded {q : α → Nat → Prop} {n : α → Nat} (v : P n)
    (h : Cert (fun p : α × Nat => q p.1 p.2)) : Cert (fun x => ∀ i, i < n x → q x i) := by
  obtain ⟨f,a,u⟩ := h
  refine ⟨fun p => (List.range (n p.1)).all fun i => f ((p.1,i),cell p.2 i),?_,fun x => ?_⟩
  · apply P.all (v.comp P.self.fst).range
    exact a.comp ((P.self.fst.fst.mk P.self.snd).mk
      (P.self.fst.snd.skipN P.self.snd).leftN)
  · simp only [List.all_eq_true,List.mem_range]
    constructor
    · intro g
      exact collect _ (fun i s => f ((x,i),s) = true) (fun i b => (u (x,i)).mp (g i b))
    · rintro ⟨t,d⟩ i r
      exact (u (x,i)).mpr ⟨_,d i r⟩

/-- A recursion history stores the newest answer at position zero. -/
private theorem history {f g : Graph} {a n y} :
    iterate f g a n y ↔ ∃ t, cell t 0 = y ∧ f a (cell t n) ∧
      ∀ i, i < n → g (pair a (pair i (cell t (n-i)))) (cell t (n-(i+1))) := by
  induction n generalizing y with
  | zero =>
    constructor
    · intro h
      exact ⟨pair y 0,by simp [cell,skip],by simpa [cell,skip,iterate] using h,
        fun i r => False.elim (Nat.not_lt_zero i r)⟩
    · rintro ⟨t,rfl,h,_⟩
      exact h
  | succ n ih =>
    rw [iterate]
    constructor
    · rintro ⟨z,h,r⟩
      obtain ⟨t,rfl,b,c⟩ := ih.mp h
      refine ⟨pair y t,by simp [cell,skip],by rw [tailCell]; exact b,fun i k => ?_⟩
      by_cases e : i = n
      · subst i
        rw [show n+1-n=0+1 by omega,tailCell,Nat.sub_self]
        simpa [cell,skip] using r
      · rw [show n+1-i=n-i+1 by omega,show n+1-(i+1)=n-(i+1)+1 by omega,
          tailCell,tailCell]
        exact c i (by omega)
    · rintro ⟨t,rfl,b,c⟩
      obtain ⟨u,v,e⟩ : ∃ u v, t = pair u v := ⟨L t,R t,(join _).symm⟩
      subst t
      refine ⟨cell v 0,ih.mpr ⟨v,rfl,by rwa [tailCell] at b,fun i h => ?_⟩,?_⟩
      · have p := c i (by omega)
        rwa [show n+1-i=n-i+1 by omega,show n+1-(i+1)=n-(i+1)+1 by omega,
          tailCell,tailCell] at p
      · have p := c n (Nat.lt_succ_self _)
        rwa [show n+1-n=0+1 by omega,tailCell,Nat.sub_self] at p

private def HasCert (f : Graph) := Cert (fun x : Nat × Nat => f x.1 x.2)

private theorem HasCert.atArgs {f : Graph} (c : HasCert f) {a b : α → Nat} (u : P a) (v : P b) :
    Cert (fun x => f (a x) (b x)) := by
  obtain ⟨r,h,k⟩ := c
  exact ⟨_,h.comp (((u.mk v).comp P.self.fst).mk P.self.snd),fun x => k (a x,b x)⟩

private theorem HasCert.steps {f g : Graph} (u : HasCert f) (v : HasCert g) :
    HasCert (fun x y => iterate f g (L x) (R x) y) := by
  unfold HasCert
  simp only [history]
  apply someCert
  apply Cert.and
  · apply eqCert <;> (try unfold cell) <;> numeric [P.skipN]
  apply Cert.and
  · apply u.atArgs <;> (try unfold cell) <;> numeric [P.skipN]
  apply bounded
  · numeric []
  apply v.atArgs <;> (try unfold cell) <;> numeric [P.skipN]

private theorem certified {f} (h : Partial f) : HasCert f := by
  induction h with
  | basic a => exact eqCert ((P.ofPR a).comp P.self.fst) P.self.snd
  | both _ _ u v =>
    exact (u.atArgs P.self.fst P.self.snd.leftN).and (v.atArgs P.self.fst P.self.snd.rightN)
  | comp _ _ u v =>
    unfold HasCert
    apply someCert
    exact (v.atArgs P.self.fst.fst P.self.snd).and (u.atArgs P.self.snd P.self.fst.snd)
  | prec _ _ u v => exact u.steps v
  | mu _ u =>
    unfold HasCert minimum
    apply Cert.and
    · apply u.atArgs <;> numeric []
    apply bounded P.self.snd
    apply someCert
    apply u.atArgs <;> numeric []

theorem graph {f} (h : Partial f) : EnumerableGraph f := by
  obtain ⟨r,⟨p,k,b⟩,d⟩ := certified h
  refine ⟨fun i => p (pair (pair (L i) (L (R i))) (R (R i))), (k.comp ((PR.fst.mk PR.snd.l).mk PR.snd.r)),?_⟩
  intro x y
  refine (d (x,y)).trans ?_
  apply exists_congr
  intro t
  have e := b ((x,y),t)
  simp only [codePair,codeNat] at e
  simp only [left,right,e,codeBit]

/-- Test for the first nonzero output by ordinary minimization at zero.
After finding its counter, recompute the output and subtract one. -/
theorem run (e : Nat) : Partial (Run e) := by
  let f := Scheme.eval e
  let test := fun x => if f x = 0 then 1 else 0
  have p : PR f := Scheme.primitive e
  have t : PR test := p.branch (PR.const 1) (PR.const 0)
  have q := Partial.comp (.basic p.predecessor) (.both (.basic PR.id) (.mu (.basic t)))
  suffices (fun x y => ∃ z, (value id x (L z) ∧ minimum (value test) x (R z)) ∧
      value (fun i => (f i).pred) z y) = Run e from this ▸ q
  funext x y
  apply propext
  change (∃ z, (x = L z ∧ minimum (value test) x (R z)) ∧ (f z).pred = y) ↔
    ∃ k, f (pair x k) = y+1 ∧ ∀ i, i < k → f (pair x i) = 0
  constructor
  · rintro ⟨z,⟨rfl,b,c⟩,d⟩
    change (if f (pair (L z) (R z)) = 0 then 1 else 0) = (0 : Nat) at b
    rw [join] at b
    refine ⟨R z,?_,fun i a => ?_⟩
    · rw [join]
      cases r : f z with
      | zero => simp [r] at b
      | succ n => rw [r] at d; exact congrArg Nat.succ d
    obtain ⟨v,h⟩ := c i a
    change (if f (pair (L z) i) = 0 then 1 else 0) = v+1 at h
    split at h <;> omega
  · rintro ⟨k,h,d⟩
    refine ⟨pair x k,⟨(left _ _).symm,?_⟩,by rw [h]; rfl⟩
    rw [right]
    exact ⟨by simp [value,test,h],fun i b => ⟨0,by simp [value,test,d i b]⟩⟩

theorem partial_iff (f : Graph) :
    Partial f ↔ SingleValued f ∧ EnumerableGraph f := by
  refine ⟨fun a => ⟨single a,graph a⟩,fun a => ?_⟩
  obtain ⟨e,h⟩ := (universal f).mpr a
  have eq : f = Run e := funext fun x => funext fun y => propext (h x y)
  exact eq.symm ▸ run e

theorem total_iff (g : Nat → Nat) : Partial (value g) ↔ Computable g :=
  ⟨graph,fun h => (partial_iff _).mpr ⟨fun _ _ _ a b => a.symm.trans b,h⟩⟩

/-- Even an immediate zero later on cannot skip an undefined earlier test. -/
theorem blocked {f : Graph} {x i j} (r : i < j) (missing : ∀ y, ¬ f (pair x i) y) :
    ¬ minimum f x j := by
  intro h
  obtain ⟨v,b⟩ := h.2 i r
  exact missing _ b

theorem first {f : Graph} {x} : minimum f x 0 ↔ f (pair x 0) 0 :=
  ⟨And.left, fun a => ⟨a,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩⟩

theorem empty : Partial (fun _ _ => False) := by
  apply (partial_iff _).mpr
  exact ⟨fun _ _ _ h => False.elim h,_,PR.const 0,fun _ _ => by simp⟩

def Recursive (g : Nat → Nat) := Partial (value g)

def Reduction (S U : Nat → Prop) :=
  ∃ g, Recursive g ∧ ∀ n, S n ↔ U (g n)

def Level₂ (S : Nat → Prop) :=
  ∃ f : Nat → Complexity.Matrix,
    Recursive (fun n => code (f (L n) (L (R n)) (R (R n)))) ∧
    ∀ e, S e ↔ ∀ i, ∃ j, f e i j = true

def Level₃ (S : Nat → Prop) :=
  ∃ f : Nat → Levels.Input,
    Recursive (fun n => code (f (L n) (L (R n)) (L (R (R n))) (R (R (R n))))) ∧
    ∀ e, S e ↔ ∀ i, ∃ j, ∀ k, f e i j k = true

def Complete₂ (S : Nat → Prop) := Level₂ S ∧ ∀ U, Level₂ U → Reduction U S
def Complete₃ (S : Nat → Prop) := Level₃ S ∧ ∀ U, Level₃ U → Reduction U S

theorem recursive_eq : Recursive = Computable := funext fun _ => propext (total_iff _)

theorem eq₂ : Complete₂ = Index.Complete₂ := by
  unfold Complete₂ Level₂ Reduction
  rw [recursive_eq]
  rfl

theorem eq₃ : Complete₃ = Index.Complete₃ := by
  unfold Complete₃ Level₃ Reduction
  rw [recursive_eq]
  rfl

theorem returns : Complete₂ ReturnsAt := eq₂.symm ▸ return_complete

theorem recovery : Complete₃ RecoversAt := eq₃.symm ▸ recovery_complete

open Interaction Classification

/-- The language of every target program is explicitly the 1-fiber
of a primitive recursive function, also on negative source instances. -/
theorem promised_membership {S} (s : Level₃ S) :
    ∃ g, PR g ∧ ∀ n, BooleanIndex (g n) ∧
      (∃ b, PR b ∧ ∀ t, X (g n) t ↔ b (serial t) = 1) ∧
      Returns (X (g n)) ∧ (S n ↔ Recovers (X (g n))) := by
  unfold Level₃ at s
  rw [recursive_eq] at s
  obtain ⟨g,h,p⟩ := promised (S := S) s
  refine ⟨g,h,fun n => ?_⟩
  obtain ⟨a,⟨b,u,v⟩,k⟩ := p n
  exact ⟨a,⟨b,u,fun t => ⟨fun z => deterministic (v _) z,
    fun e => by
      have z := v (serial t)
      rw [e] at z
      exact z⟩⟩,k⟩

end TLCA18.Index.Kleene
