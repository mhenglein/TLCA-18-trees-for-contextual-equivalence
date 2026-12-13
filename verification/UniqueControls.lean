import UniqueTower

/-! The choice operator must check for a previously surviving witness.
These controls exercise both outcomes at nonzero times. -/
namespace TLCA18.UniqueRows
open Index Oracle Divergent

def sample (z : Nat) := L z = 0 ∨ R z = 0

theorem sampleCost (B) : Reduces sample B := by
  let b := fun z => decide (L z = 0) || decide (R z = 0)
  have t : P b := (P.self.leftN.test (P.const 0)).disj (P.self.rightN.test (P.const 0))
  exact ⟨ce_iff.mpr ((basic t).congr fun _ => by simp [sample,b]),
    ce_iff.mpr ((basic t.neg).congr fun _ => by simp [sample,b,neg])⟩

theorem absent : (∀ t, ¬ winner sample (pair 0 t)) ∧
    ∀ k, ¬ tail (winner sample) (pair 0 k) := by
  simp [tailIff,winner,sample]

theorem competing :
    ¬ sample (pair 1 1) ∧ ¬ sample (pair 1 2) ∧
    winner sample (pair 1 1) ∧ ¬ winner sample (pair 1 2) ∧
    tail (winner sample) (pair 1 1) ∧ ¬ tail (winner sample) (pair 1 2) := by
  have a : winner sample (pair 1 1) := by
    simp [winner,earlier,sample]
  have last {t} (v : winner sample (pair 1 t)) := unique v a
  refine ⟨by simp [sample],by simp [sample],a,
    fun h => by have := last h; omega,?_,?_⟩
  · exact ⟨1,by simp,by simpa using a⟩
  · simp only [tail,left,right]
    rintro ⟨t,d,v⟩
    have := last v
    omega

/-- The numerical condition is inhabited even at the fourth jump. -/
theorem atFourth :
    Projects (jump third) ∧ Single second (jump third) := by
  have b : Reduces second third := (jumpStrict second).1
  have c : Reduces third (jump third) := (jumpStrict third).1
  have h := ofTwoSteps (F := jump third) ⟨third,b,jumpCE second,c,jumpCE third⟩
  exact ⟨h,(singleIff (b.trans c)).mp h⟩

end TLCA18.UniqueRows
