import HitCompare
import MixedProjection

/-! Three different patterns in a single store. The all-positive row
is an infinite set of discrepancies, the next has its only hit at 1. -/
namespace TLCA18.Hits
open Interaction T Index Degree Oracle Ribbon

def sample (z : Nat) := L z = 0 ∨ L z = 1 ∧ R z = 1

theorem sampleDifference : Divergent.Difference second sample := by
  apply Tagged.easy
  apply ce_iff.mpr
  apply (basic ((P.self.leftN.test (P.const 0)).disj
    ((P.self.leftN.test (P.const 1)).conj (P.self.rightN.test (P.const 1))))).congr
  intro z
  simp [sample]

def SampleTests (s : Store) :=
  (∀ k, ¬ (Answer s (cell s (pair 0 (pair 0 k))) ↔
    Answer s (cell s (pair 1 (pair 0 k))))) ∧
  (Answer s (cell s (pair 0 (pair 1 0))) ↔ Answer s (cell s (pair 1 (pair 1 0)))) ∧
  ¬ (Answer s (cell s (pair 0 (pair 1 1))) ↔ Answer s (cell s (pair 1 (pair 1 1)))) ∧
  ¬ EqX (system s) (s.tape 0 0 0) (s.tape 1 0 0) ∧
  ¬ EqX (system s) (s.tape 0 1 0) (s.tape 1 1 0) ∧
  EqX (system s) (s.tape 0 2 0) (s.tape 1 2 0)

theorem checks {s : Store} (r : Reads s sample) : SampleTests s := by
  have bit (e k : Nat) :
      (¬ (Answer s (cell s (pair 0 (pair e k))) ↔
        Answer s (cell s (pair 1 (pair e k))))) ↔ sample (pair e k) := by
    rw [cellAnswer,cellAnswer,r _ _ (by simp)]
    simp [Tagged.opposite]
  have eq := row r (F := fun i => ∃ k, sample (pair i k)) (fun _ => Iff.rfl)
  refine ⟨fun k => (bit _ k).mpr (by simp [sample]),
    Classical.byContradiction fun h => ?_,(bit _ _).mpr (by simp [sample]),
    fun h => (eq 0).mp h ⟨3,by simp [sample]⟩,
    fun h => (eq 1).mp h ⟨1,by simp [sample]⟩,(eq 2).mpr ?_⟩
  · have a := (bit 1 0).mp h
    simp [sample] at a
  · simp [sample]

theorem firstExample : Mixed.PureProjection (jump zero) := by
  have d : Reduces (fun z => jump zero (L z)) (jump zero) :=
    (Reduces.refl _).pre P.self.leftN (fun _ => Iff.rfl)
  exact ⟨Reduces.refl _,_,Tagged.easy (d.trans (jumpStrict _).1).1,d,by simp⟩

theorem noZero : ¬ ∃ F, Mixed.PureProjection F ∧ Reduces F zero := by
  rintro ⟨F,h,a⟩
  exact (jumpStrict zero).2 (h.1.trans a)

end TLCA18.Hits
