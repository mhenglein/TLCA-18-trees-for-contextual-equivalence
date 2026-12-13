import DivergentFloor

/-! Passive tests only run to Ω followed by one argument on both sides.
Active tests apply the same simultaneous substitution to each input. -/
namespace TLCA18.Divergent
open Interaction T

def Probe (X : T → Prop) (M N : T) :=
  ∀ (C : Context) (a b : T), Hs (C.fill M id) (loop ⬝ a) →
    Hs (C.fill N id) (loop ⬝ b) → (Reaches X a ↔ Reaches X b)

def Profile (X : T → Prop) (M N : T) :=
  ∀ s : Nat → T, SA X (M.sub s) ↔ SA X (N.sub s)

variable {p q u v M N : T} {X : T → Prop} {s t : Nat → T} {ρ : Nat → Nat} {k : Nat}

theorem necessary (h : NamedEquiv (SA X) M N) : Probe X M N ∧ Profile X M N := by
  have e : EquivAt (SA X) M N := (named_equiv (.active X)).mp h
  constructor
  · intro C a b f g
    exact channel.symm.trans ((sa_head f).symm.trans
      ((e C).trans ((sa_head g).trans channel)))
  · intro σ
    let n := max (width M) (width N)
    have run (z : T) (h : z.Scoped n) :
        Hs (((wrap n).supply (args n σ)).fill z id) (z.sub σ) := by
      rw [Context.supplied,wrap_eq h]
      exact supply_head z n σ (.inl h)
    exact (sa_head (run M (scope_width (Nat.le_max_left _ _)))).symm.trans
      ((e _).trans (sa_head (run N (scope_width (Nat.le_max_right _ _)))))

/-- The indices at the current position came through k surrounding binders. -/
def Scope (k : Nat) (ρ : Nat → Nat) :=
  ∀ C : Context, ∃ D : Context, ∀ z : T, D.fill z id = pad k (C.fill z ρ)

def Env (k : Nat) (s : Nat → T) := ∀ i, k ≤ i → s i = .var (i-k)

theorem Scope.bind (a : Scope k ρ) (x : Nat) : Scope (k+1) (enter x ρ) := by
  intro C
  obtain ⟨D,g⟩ := a (C.bind x)
  refine ⟨D,fun z => ?_⟩
  rw [g,Context.fill]
  generalize C.fill z (enter x ρ) = w
  clear a g
  induction k with
  | zero => rfl
  | succ n ih => exact congrArg lam ih

theorem Env.extend (a : Env k s) (u : T) : Env (k+1) (ext u s) := by
  rintro (_|i) h
  · omega
  · rw [ext_succ,a i (by omega),Nat.succ_sub_succ_eq_sub]

/-- A delayed argument may be duplicated arbitrarily by a surrounding term. -/
def Keep (X : T → Prop) (p q : T) :=
  ∀ z : T, Reaches X (z.inst p) ↔ Reaches X (z.inst q)

theorem Probe.keep (h : Probe X M N) (C : Context) (a : Scope k ρ) (d : Env k s) :
    Keep X ((C.fill M ρ).sub s) ((C.fill N ρ).sub s) := by
  intro z
  let test := lam (loop ⬝ z)
  let shift := fun i => i+k
  obtain ⟨D,g⟩ := a (.right (test.ren shift) C)
  have eq : (test.ren shift).sub s = test := by
    rw [sub_ren,show (fun i => s (shift i)) = T.var by
      funext i; simp [shift,d (i+k) (by omega)],sub_id]
  have run (m : T) : Hs ((D.supply (args k s)).fill m id)
      (loop ⬝ z.inst ((C.fill m ρ).sub s)) := by
    rw [Context.supplied,g,Context.fill]
    apply (supply_head _ k s (.inr d)).trans
    rw [sub_app,eq]
    have j := H.root (b := loop ⬝ z) (u := (C.fill m ρ).sub s)
    simpa only [test,inst,sub_app,loop_closed.sub] using j.hs
  exact h _ _ _ (run M) (run N)

theorem Keep.direct (h : Keep X p q) : Reaches X p ↔ Reaches X q := h (.var 0)

theorem exchange (d : ∀ i, Keep X (s i) (t i)) (p : T) :
    Reaches X (p.sub s) ↔ Reaches X (p.sub t) := by
  let mix := fun n i => if i < n then t i else s i
  have go (n : Nat) : Reaches X (p.sub s) ↔ Reaches X (p.sub (mix n)) := by
    induction n with
    | zero => simp [mix]
    | succ n ih =>
      let hole := fun i => if i = n then T.var 0 else (mix n i).ren Nat.succ
      have put (x : T) : (p.sub hole).inst x =
          p.sub (fun i => if i = n then x else mix n i) := by
        unfold inst
        rw [sub_sub]
        apply congrArg (fun f => p.sub f)
        funext i
        by_cases e : i = n
        · simp [hole,e]
        · exact (show ((hole i).inst x) = _ by simp [hole,e])
      have h := d n (p.sub hole)
      rw [put,put] at h
      have u : (fun i => if i = n then s n else mix n i) = mix n := by
        funext i
        by_cases e : i = n <;> simp [mix,e]
      have v : (fun i => if i = n then t n else mix n i) = mix (n+1) := by
        funext i
        unfold mix
        split
        · subst i; simp
        · split <;> split <;> first | rfl | omega
      rw [u,v] at h
      exact ih.trans h
  have z := go (width p)
  rwa [(scope_width (t := p) (Nat.le_refl _)).sub_congr (s := mix (width p)) (r := t)
    (fun i hi => ite_eq_left hi)] at z

theorem keepSub (d : ∀ i, Keep X (s i) (t i)) (p : T) : Keep X (p.sub s) (p.sub t) := by
  intro z
  have eq (r : Nat → T) : z.inst (p.sub r) =
      (z.sub (ext p (fun i => .var (i + width p)))).sub
        (fun i => if i < width p then r i else .var (i - width p)) := by
    unfold inst
    rw [sub_sub]
    apply congrArg (fun f => z.sub f)
    funext i
    cases i with
    | zero =>
      exact (scope_width (t := p) (Nat.le_refl _)).sub_congr (fun i hi => (ite_eq_left hi).symm)
    | succ i => simp; omega
  rw [eq,eq]
  apply exchange
  intro i
  by_cases b : i < width p
  · simp only [ite_eq_left b]; exact d i
  · simp only [ite_eq_right b]; exact fun _ => Iff.rfl

theorem Keep.app (d : Keep X p q) (a : Keep X u v) : Keep X (p ⬝ u) (q ⬝ v) := by
  apply keepSub (s := ext p (ext u T.var)) (t := ext q (ext v T.var))
    _ (.var 0 ⬝ .var 1)
  rintro (_|_|i)
  · exact d
  · exact a
  · exact fun _ => Iff.rfl

end TLCA18.Divergent
