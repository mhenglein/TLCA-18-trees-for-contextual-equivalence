import BerTree

/-! Confluence makes the finite-address definition independent of every
choice of reduct. These equations also give the recursive tree reading. -/
namespace TLCA18.Ber
open Interaction T Realizer

variable {p q u v : T} {a b : Nat} {w : List Nat}

theorem Seen.back (e : Red p q) (s : Seen q w a) : Seen p w a := by
  cases s with
  | var r => exact .var (e.trans r)
  | lam r => exact .lam (e.trans r)
  | app r k => exact .app (e.trans r) k
  | body r h => exact .body (e.trans r) h
  | left r k h => exact .left (e.trans r) k h
  | right r k h => exact .right (e.trans r) k h

theorem Seen.forward (e : Red p q) (s : Seen p w a) : Seen q w a := by
  induction s generalizing q with
  | var r =>
    obtain ⟨_,d,k⟩ := e.join r
    rw [k.var_inv] at d
    exact .var d
  | lam r =>
    obtain ⟨_,d,k⟩ := e.join r
    obtain ⟨_,rfl,_⟩ := k.lam_inv
    exact .lam d
  | body r _ ih =>
    obtain ⟨_,d,k⟩ := e.join r
    obtain ⟨_,rfl,f⟩ := k.lam_inv
    exact .body d (ih f)
  | app r h =>
    obtain ⟨_,d,k⟩ := e.join r
    obtain ⟨_,_,rfl,f,_⟩ := k.app_inv h
    exact .app d (fun a => h (CanLam.back f a))
  | left r h _ ih =>
    obtain ⟨_,d,k⟩ := e.join r
    obtain ⟨_,_,rfl,f,_⟩ := k.app_inv h
    exact .left d (fun a => h (CanLam.back f a)) (ih f)
  | right r h _ ih =>
    obtain ⟨_,d,k⟩ := e.join r
    obtain ⟨_,_,rfl,f,g⟩ := k.app_inv h
    exact .right d (fun a => h (CanLam.back f a)) (ih g)

theorem invariant (e : Red p q) : Same p q :=
  fun _ _ => ⟨Seen.forward e,Seen.back e⟩

theorem Seen.top (h : Seen p w a) : Top p := by
  cases h with
  | var r | lam r | body r _ => exact ⟨_,r,trivial⟩
  | app r k | left r k _ | right r k _ => exact ⟨_,r,k⟩

theorem bottom : Root p ↔ ∀ w a, ¬ Seen p w a := by
  rw [root_iff]
  refine ⟨fun h _ _ d => h d.top,?_⟩
  rintro h ⟨t,r,k⟩
  cases t with
  | var => exact h _ _ (.var r)
  | lam => exact h _ _ (.lam r)
  | app => exact h _ _ (.app r k)

theorem variableLabel {i} : Seen (.var i) w a ↔ w = [] ∧ a = i+2 := by
  constructor
  · intro h
    cases h with
    | var r => cases r.var_inv; exact ⟨rfl,rfl⟩
    | lam r | app r _ | body r _ | left r _ _ | right r _ _ => cases r.var_inv
  · rintro ⟨rfl,rfl⟩; exact .var .refl

theorem lambdaLabel : Seen (.lam p) w a ↔
    w = [] ∧ a = 0 ∨ ∃ z, w = 0::z ∧ Seen p z a := by
  constructor
  · intro h
    cases h with
    | lam => exact .inl ⟨rfl,rfl⟩
    | body r d =>
      obtain ⟨_,e,k⟩ := r.lam_inv
      cases e
      exact .inr ⟨_,rfl,d.back k⟩
    | var r | app r _ | left r _ _ | right r _ _ =>
      obtain ⟨_,e,_⟩ := r.lam_inv
      cases e
  · rintro (⟨rfl,rfl⟩|⟨_,rfl,d⟩)
    · exact .lam .refl
    · exact .body .refl d

theorem appLabel (no : ¬ CanLam p) : Seen (p ⬝ q) w a ↔
    w = [] ∧ a = 1 ∨ (∃ z, w = 0::z ∧ Seen p z a) ∨ ∃ z, w = 1::z ∧ Seen q z a := by
  constructor
  · intro h
    cases h with
    | app => exact .inl ⟨rfl,rfl⟩
    | left r _ d =>
      obtain ⟨_,_,e,k,_⟩ := r.app_inv no
      cases e
      exact .inr (.inl ⟨_,rfl,d.back k⟩)
    | right r _ d =>
      obtain ⟨_,_,e,_,k⟩ := r.app_inv no
      cases e
      exact .inr (.inr ⟨_,rfl,d.back k⟩)
    | var r | lam r | body r _ =>
      obtain ⟨_,_,e,_⟩ := r.app_inv no
      cases e
  · rintro (⟨rfl,rfl⟩|⟨_,rfl,d⟩|⟨_,rfl,d⟩)
    · exact .app .refl no
    · exact .left .refl no d
    · exact .right .refl no d

theorem unique (s : Seen p w a) (t : Seen p w b) : a = b := by
  induction w generalizing p with
  | nil =>
    obtain ⟨m,r,h⟩ := s.top
    have d := s.forward r
    have e := t.forward r
    cases m with
    | var => exact (variableLabel.mp d).2.trans (variableLabel.mp e).2.symm
    | lam => simp [lambdaLabel] at d e; exact d.trans e.symm
    | app => simp [appLabel h] at d e; exact d.trans e.symm
  | cons i w ih =>
    obtain ⟨m,r,h⟩ := s.top
    have d := s.forward r
    have e := t.forward r
    cases m with
    | var => simp [variableLabel] at d
    | lam => simp [lambdaLabel,and_assoc] at d e; exact ih d.2 e.2
    | app =>
      simp [appLabel h,and_assoc] at d e
      rcases d with ⟨rfl,d⟩ | ⟨rfl,d⟩ <;> simp at e <;> exact ih d e

theorem sameApp (h : ¬ CanLam p) (k : ¬ CanLam q) :
    Same (p ⬝ u) (q ⬝ v) ↔ Same p q ∧ Same u v := by
  constructor
  · intro d
    constructor
    · intro w a
      simpa [appLabel h,appLabel k] using d (0::w) a
    · intro w a
      simpa [appLabel h,appLabel k] using d (1::w) a
  · rintro ⟨l,r⟩ w a
    simp only [appLabel h,appLabel k,l _ _,r _ _]

theorem sameDual : Same (dual p u) (dual q v) ↔ Same p q ∧ Same u v := by
  have h : ¬ CanLam (.var 0) := (Neutral.var 0).noLam
  have equiv : Same (dual p u) (dual q v) ↔
      Same (.var 0 ⬝ p ⬝ u) (.var 0 ⬝ q ⬝ v) := by
    constructor
    · intro e w a; simpa [dual,lambdaLabel] using e (0::w) a
    · intro e w a; simp only [dual,lambdaLabel,e _ _]
  rw [equiv,sameApp (app_not_lam h) (app_not_lam h),sameApp h h]
  exact ⟨fun g => ⟨g.1.2,g.2⟩,fun g => ⟨⟨fun _ _ => Iff.rfl,g.1⟩,g.2⟩⟩

/-- A stream comparison reduces to independent comparisons of the rows. -/
theorem streamEq {S P : Nat → T} {R A : T}
    (d : ∀ i, Red (S i) (dual (P i) (S (i+1)))) (e : Red R (dual A R)) :
    Same (S 0) R ↔ ∀ i, Same (P i) A := by
  constructor
  · intro h
    have aux (i) (g : Same (S i) R) : Same (P i) A ∧ Same (S (i+1)) R :=
      sameDual.mp (fun w a => (invariant (d i) w a).symm.trans ((g w a).trans (invariant e w a)))
    have every (i) : Same (S i) R := by
      induction i with
      | zero => exact h
      | succ i ih => exact (aux i ih).2
    exact fun i => (aux i (every i)).1
  · intro h w a
    have allRows (n i) (l : w.length ≤ n) : Seen (S i) w a ↔ Seen R w a := by
      induction n generalizing i w with
      | zero =>
        have : w = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero l)
        rw [this,invariant (d i) _ _,invariant e _ _]
        simp [dual,lambdaLabel]
      | succ n ih =>
        rw [invariant (d i) _ _,invariant e _ _]
        have k := (Neutral.var 0).noLam
        have inner : Same (.var 0 ⬝ P i) (.var 0 ⬝ A) :=
          (sameApp k k).mpr ⟨fun _ _ => Iff.rfl,h i⟩
        cases w with
        | nil => simp [dual,lambdaLabel]
        | cons x w =>
          cases w with
          | nil => simp [dual,lambdaLabel,appLabel (app_not_lam k),and_assoc]
          | cons j z =>
            have smaller : Seen (S (i+1)) z a ↔ Seen R z a :=
              ih z (i+1) (by simp at l; omega)
            simp [dual,lambdaLabel,appLabel (app_not_lam k),and_assoc,inner _ _,smaller]
    exact allRows w.length 0 (Nat.le_refl _)

end TLCA18.Ber
