import DegreeParity

/-! Both polarities have a Π₃ definition. With no path, agreement
fails. On a valid path, parity zero must hold in every context, whereas
parity one only needs one context. -/
namespace TLCA18.Degree
open Interaction T Index Ber

def Side (neg : Bool) (m : Bank) (p q : T) :=
  if neg then ¬ Agree m p q else Agree m p q

def selectContext (neg : Bool) (c d : Nat) := if neg then d else c

variable {neg : Bool} {m : Bank} {p q : T}

theorem encoded : Agree m p q ↔ ∀ c, same m p q c :=
  (named_equiv (.active (target m))).trans encodedContexts

theorem side_iff : Side neg m p q ↔
    (neg = false → D m p q) ∧ ∀ l, check m p q l = true →
      ∀ c, ∃ d, bit (¬ same m p q (selectContext neg c d)) = neg := by
  cases neg with
  | false =>
    simp only [Side,selectContext,ite_false,Bool.false_eq_true,bit_false,Classical.not_not]
    constructor
    · exact fun h => ⟨fun _ => connected h,fun _ _ c => ⟨0,encoded.mp h c⟩⟩
    · rintro ⟨x,y⟩
      obtain ⟨l,d⟩ := x trivial
      exact encoded.mpr fun c => (y l d c).choose_spec
  | true =>
    simp only [Side,selectContext,ite_true,bit_true]
    constructor
    · intro h
      refine ⟨by simp,fun _ _ _ => ?_⟩
      exact Classical.byContradiction fun d =>
        h (encoded.mpr fun c => Classical.byContradiction (fun z => d ⟨c,z⟩))
    · rintro ⟨_,y⟩ h
      obtain ⟨l,r⟩ := connected h
      obtain ⟨c,z⟩ := y l r 0
      exact z (encoded.mp h c)

def stage (neg : Bool) (m : Bank) (p q : T) (x y s : Nat) :=
  (neg || check m p q (read (L y))) &&
  (!check m p q (read (L x)) ||
    decide (parity m (read (L x)) (selectContext neg (L (R x)) (L (R y)))
      (max (R (R x)) (L (R (R y)))) (max (R (R (R y))) s) = code neg))

theorem stage_iff : Side neg m p q ↔ Levels.TrueRows (stage neg m p q) := by
  rw [side_iff]
  unfold Levels.TrueRows stage
  simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · rintro ⟨h,g⟩ x
    obtain ⟨n,u⟩ : ∃ n, neg = true ∨ check m p q (read n) = true := by
      cases neg with
      | true => exact ⟨0,.inl rfl⟩
      | false =>
        obtain ⟨l,b⟩ := h rfl
        exact ⟨code l,.inr (by simpa)⟩
    cases eq : check m p q (read (L x)) with
    | false => exact ⟨pair n 0,fun _ => ⟨by simpa only [left],.inl rfl⟩⟩
    | true =>
      obtain ⟨d,z⟩ := g _ eq (L (R x))
      obtain ⟨k,w⟩ := pathLimit eq
      obtain ⟨t,e⟩ := w (max (R (R x)) k) (Nat.le_max_right _ _)
        (selectContext neg (L (R x)) d)
      refine ⟨pair n (pair d (pair k t)),fun s => ⟨by simpa only [left],.inr ?_⟩⟩
      simp only [left,right,e _ (Nat.le_max_left t s),z]
  · intro h
    constructor
    · intro f
      obtain ⟨y,d⟩ := h 0
      exact ⟨_,(d 0).1.resolve_left (by simp [f])⟩
    · intro l w c
      obtain ⟨K,z⟩ := pathLimit w
      obtain ⟨y,d⟩ := h (pair (code l) (pair c K))
      simp only [left,right,Index.recover,w,Bool.true_eq_false,false_or] at d
      refine ⟨L (R y),Enc.inj ?_⟩
      obtain ⟨s,r⟩ := z (max K (L (R (R y)))) (Nat.le_max_left _ _)
        (selectContext neg c (L (R y)))
      exact (r _ (Nat.le_max_right (R (R (R y))) s)).symm.trans (d s).2

def decision (m : Bank) := AtPair (Agree m)
def matrix (neg : Bool) (m : Bank) (n : Nat) :=
  stage neg m (read (L n)) (read (R n))

theorem matrixP (neg : Bool) (m : Bank) : MatrixPR (matrix neg m) := by
  have chk {x y z : Four → Nat} (u : P x) (v : P y) (w : P z) :
      P (fun t => check m (read (x t)) (read (y t)) (read (z t))) :=
    (checkP m).comp (u.decode.mk (v.decode.mk w.decode))
  have par {x c k s : Four → Nat} (u : P x) (v : P c) (w : P k) (r : P s) :
      P (fun t => parity m (read (x t)) (c t) (k t) (s t)) :=
    (parityP m).comp (u.decode.mk (v.mk (w.mk r)))
  unfold MatrixPR matrix stage selectContext
  numeric [chk,par]

theorem both (m : Bank) : Pi₃ (decision m) ∧ Pi₃ (fun n => ¬ decision m n) :=
  ⟨normal₃.mpr ⟨_,matrixP false m,fun _ => stage_iff (neg := false)⟩,
   normal₃.mpr ⟨_,matrixP true m,fun _ => stage_iff (neg := true)⟩⟩

end TLCA18.Degree
