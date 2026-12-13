import MixedCost

/-! Pure projection with witness relation computable from its domain.
No access to the second jump is assumed of the domain. -/
namespace TLCA18.Mixed
open Interaction T Index Oracle Ber Divergent

variable {X : T → Prop} {p q : T}

theorem split :
    ¬ NamedEquiv (SA X) p q ↔ ∃ j, Across (Witness X) p q j := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    apply (named_equiv (.active X)).mpr
    apply encodedContexts.mpr
    intro j
    let C := context (read j)
    have same (a : ¬ Weak (C.fill p id) ∨ ¬ Weak (C.fill q id)) :
        SA X (C.fill p id) ↔ SA X (C.fill q id) := by
      have e : NamedEquiv (SA X) (C.fill p id) (C.fill q id) :=
        Classical.byContradiction fun f => no ⟨j,a,f⟩
      simpa only [Context.named,ren_id] using e .hole
    exact ⟨fun a => (same (.inl (activeDiverges a))).mp a,
           fun b => (same (.inr (activeDiverges b))).mpr b⟩
  · rintro ⟨j,_,bad⟩ h
    exact bad (congruence h _)

def PureProjection (F : Pred) :=
  Reduces first F ∧ ∃ U, Difference second U ∧ Reduces U F ∧
    ∀ i, F i ↔ ∃ j, U (pair i j)

theorem projects (d : Enumerable X) : PureProjection (neg (Spectrum.decision X)) := by
  have a : P leftInput := P.self.leftN.decode
  have b : P rightInput := P.self.rightN.decode
  have i := insideP a
  have j := insideP b
  have h := (Reduces.refl (neg (Spectrum.decision X))).flip
  rw [doubleNeg] at h
  refine ⟨(Spectrum.firstBound X).trans h,_,witnessCost d i j,witnessDecision i j X,fun n => ?_⟩
  simpa only [neg,Spectrum.decision,AtPair,left,right,inside,leftInput,rightInput,Across]
    using (split (X := X) (p := leftInput n) (q := rightInput n))

theorem PureProjection.forget {F} (h : PureProjection F) : Projects F := by
  obtain ⟨a,U,⟨A,D,b,d,e⟩,v,p⟩ := h
  exact ⟨a,zero,U,A,D,ce_iff.mpr ((basic (P.const false)).congr fun _ => by simp [zero]),
    v,b,d,e,fun i => by simpa [zero] using p i⟩

end TLCA18.Mixed
