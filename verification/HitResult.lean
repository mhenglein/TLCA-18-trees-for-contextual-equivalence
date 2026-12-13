import HitSplit
import HitSupply
import HitExamples

/-! Combine numerical spreading with the endpoint comparison. -/
namespace TLCA18.Hits
open Interaction T Index Degree Oracle Ribbon

variable {V F : Pred}

theorem fromDifference (d : Divergent.Difference second V) : ∃ s : Store, Reads s V := by
  obtain ⟨A,D,a,b,r⟩ := d
  obtain ⟨s,k⟩ := Ribbon.supply (Tagged.dataCE a b)
  have t := k (Allowed s) (identity _)
  refine ⟨s,fun i j g => ?_⟩
  unfold Answer AnswerX
  rw [t,t,r]
  by_cases x : L i = 0 <;> by_cases y : L j = 0 <;>
    by_cases p : A (R j) <;> by_cases q : D (R j) <;>
    simp [Tagged.opposite,Tagged.data,g,x,y,p,q]

/-- The lower reduction even produces two closed programs. -/
def ClosedMap (F E : Pred) :=
  ∃ f : Nat → Nat, P f ∧ ∀ n,
    (Index.read (L (f n)) : T).Closed ∧ (Index.read (R (f n)) : T).Closed ∧
      (F n ↔ ¬ E (f n))

theorem closedLower {s : Store} (t : Reads s V) (p : ∀ i, F i ↔ ∃ k, V (pair i k)) :
    ClosedMap F (Ber.AtPair (EqX (system s))) := by
  refine ⟨Series.startCode (system s),Series.startP _,fun i => ?_⟩
  simp only [Ber.AtPair,Series.startCode,left,right,Index.recover,system]
  exact ⟨(run s 0 i).closed 0,(run s 1 i).closed 0,
    Classical.not_not.symm.trans (not_congr (row t p i).symm)⟩

theorem realize (h : Mixed.PureProjection F) :
    ∃ x : T → Bool, P x ∧ ManyOne F (neg (Problem x)) ∧
      Reduces (Problem x) F ∧ ClosedMap F (Problem x) := by
  obtain ⟨V,d,p,b⟩ := split h
  obtain ⟨s,t⟩ := fromDifference d
  refine ⟨decideX (system s),decideXP _,?_⟩
  rw [transfer]
  exact ⟨lower t p,upper t h.1 (b _ (positionsCE s)),closedLower t p⟩

theorem controls : ∃ s : Store, SampleTests s := by
  obtain ⟨s,r⟩ := fromDifference sampleDifference
  exact ⟨s,checks r⟩

end TLCA18.Hits
