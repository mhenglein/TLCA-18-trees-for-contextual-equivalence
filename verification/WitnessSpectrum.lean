import TLCA18
import WitnessInfinite
import WitnessLevels

/-! Finite witnesses strictly restrict the degree spectrum.
All restrictions in this file apply to a numerical graph, never
to the sets of allowed lambda terms. -/
namespace TLCA18
open Interaction Index Oracle

def RestrictedProjection (M : Pred → Prop) (S : Pred) :=
  ∃ G, Adaptive S G ∧ Adaptive G S ∧ Adaptive (jump zero) G ∧
    ∃ V, Divergent.Difference second V ∧ Adaptive V G ∧
      (∀ i, G i ↔ ∃ j, V (pair i j)) ∧ M V

def UniqueWitnesses (V : Pred) :=
  ∀ i j k, V (pair i j) → V (pair i k) → j = k

variable {M : Pred → Prop} {S : Pred}

/-- Sufficiency preserves the exact degree for every extra graph
condition, regardless of comparability with the second jump. -/
theorem restrictedSufficient (h : RestrictedProjection M S) :
    ∃ x : T → Bool, P x ∧ Adaptive S (agreementAt x) ∧ Adaptive (agreementAt x) S := by
  obtain ⟨G,a,b,d,V,v,u,y,_⟩ := h
  exact (primitiveSpectrum S).mpr ⟨G,a,b,d,V,v,u,y⟩

theorem uniqueFinite (h : RestrictedProjection UniqueWitnesses S) :
    RestrictedProjection Witness.FiniteRows S := by
  obtain ⟨G,a,b,d,V,v,u,y,k⟩ := h
  exact ⟨G,a,b,d,V,v,u,y,Witness.uniqueFinite k⟩

/-- Both refinements work on both comparable cones. -/
theorem comparableUnique (c : Adaptive S second ∨ Adaptive second S) :
    Occurs S ↔ RestrictedProjection UniqueWitnesses S := by
  constructor
  · intro h
    obtain ⟨G,a,b,d,V,v,u,y⟩ := (degreeSpectrum S).mp h
    refine ⟨G,a,b,d,?_⟩
    simp only [adaptive_iff] at c a b d u ⊢
    rcases c with l|l
    · refine ⟨_,Witness.zeroDifference (Tagged.easy (b.trans l).1),
        Witness.zeroDecision (Reduces.refl G),by simp [Witness.zeroGraph],?_⟩
      intro i j k x z
      simp [Witness.zeroGraph] at x z
      exact x.1.trans z.1.symm
    · have r : Mixed.PureProjection G := ⟨d,V,v,u,y⟩
      obtain ⟨_,e,g,_,p,q⟩ := (UniqueRows.singleIff (l.trans a)).mp r.forget
      exact ⟨_,e,g,p,q⟩
  · intro h
    obtain ⟨_,p,a,b⟩ := restrictedSufficient h
    exact ⟨_,(p.comp P.self.decode).encode.num.computable,a,b⟩

/-- One representative, with an explicit three-change upper bound,
is realized on all pairs by a primitive recursive parameter. For
every equivalent G and every proposed graph V decided by G, infinitely
many rows have arbitrarily large witnesses. -/
theorem infiniteWitnesses :
    ∃ (F : Pred) (x : T → Bool), P x ∧
      Adaptive F (agreementAt x) ∧ Adaptive (agreementAt x) F ∧
      Hits.ClosedMap F (agreementAt x) ∧
      Witness.Three second F ∧ Strict (jump zero) F ∧ Strict F third ∧
      ¬ Adaptive F second ∧ ¬ Adaptive second F ∧
      ∀ G V, Adaptive F G → Adaptive G F →
        Divergent.Difference second V → Adaptive V G →
        (∀ i, G i ↔ ∃ j, V (pair i j)) →
        ∀ n, ∃ i, n ≤ i ∧ ∀ k, ∃ j, k ≤ j ∧ V (pair i j) := by
  obtain ⟨a,V,d,u,y⟩ := Witness.projects
  obtain ⟨x,p,_,b,c,t⟩ := realizeProjection (adaptive_iff.mpr a) ⟨V,d,adaptive_iff.mpr u,y⟩
  refine ⟨_,x,p,b,c,t,Witness.exampleThree,Witness.location.1,Witness.location.2,
    fun h => Witness.incomparable.1 (adaptive_iff.mp h),
    fun h => Witness.incomparable.2 (adaptive_iff.mp h),?_⟩
  intro G U l r h g
  exact Witness.infinite (adaptive_iff.mp l) (adaptive_iff.mp r) h (adaptive_iff.mp g)

/-- Strict failure of necessity even when finiteness has no effective
bound and the representative may change. -/
theorem finiteWitnessSeparation :
    ∃ S, Occurs S ∧ ¬ RestrictedProjection Witness.FiniteRows S ∧
      ¬ RestrictedProjection UniqueWitnesses S := by
  have occ : Occurs Witness.exampleSet := by
    obtain ⟨a,V,d,u,y⟩ := Witness.projects
    have r := adaptive_iff.mpr (Reduces.refl Witness.exampleSet)
    exact (degreeSpectrum _).mpr ⟨_,r,r,adaptive_iff.mpr a,V,d,adaptive_iff.mpr u,y⟩
  have n : ¬ RestrictedProjection Witness.FiniteRows Witness.exampleSet := by
    rintro ⟨G,a,b,_,V,d,g,p,q⟩
    exact Witness.noEquivalent (adaptive_iff.mp a) (adaptive_iff.mp b) d (adaptive_iff.mp g) p q
  exact ⟨_,occ,n,fun h => n (uniqueFinite h)⟩

end TLCA18
