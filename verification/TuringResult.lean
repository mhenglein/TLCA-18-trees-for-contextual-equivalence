import HistoryDiagonal
import MarkBank
import TuringCompare

/-! Realization over the second jump. The oracle changes with S only
through a finite primitive recursive matrix for its complement. -/
namespace TLCA18.PathOracle
open Interaction Index Degree Oracle

theorem realize {S : Pred} (h : Pi₃ (neg S)) (d : Reduces second S) :
    ∃ x : T → Bool, P x ∧ ManyOne S (Problem x) ∧ Reduces (Problem x) S := by
  obtain ⟨m,a,b⟩ := markBankBits (S := S) h
  have on : bits m 0 := by
    unfold bits
    rw [a]
    exact ⟨_,.refl,.root loop_root⟩
  refine ⟨allowed m,allowedP m,?_⟩
  rw [transferred]
  exact ⟨lower (m := m) on b,upper m d (readBits (m := m) on b)⟩

def Inside (S : Pred) := Oracle.Strict second S ∧ Oracle.Strict S third

theorem inside {S : Pred} (h : CE second S) (r : Inside S) :
    ∃ x, P x ∧ Inside (Problem x) ∧ Reduces S (Problem x) ∧ Reduces (Problem x) S := by
  obtain ⟨⟨d,n⟩,v,w⟩ := r
  obtain ⟨x,a,y,z⟩ := realize (sigmaThree h) d
  have t := ofManyOne y
  exact ⟨x,a,⟨⟨d.trans t,fun q => n (t.trans q)⟩,z.trans v,fun q => w (q.trans z)⟩,t,z⟩

theorem middle : ∃ x, P x ∧ Inside (Problem x) := by
  obtain ⟨S,h,r⟩ := History.intermediate second
  obtain ⟨x,a,b,_⟩ := inside h r
  exact ⟨x,a,b⟩

/-- Two such parameters even give mutually incomparable decision problems. -/
theorem incomparable :
    ∃ x y, P x ∧ P y ∧ Inside (Problem x) ∧ Inside (Problem y) ∧
      ¬ Reduces (Problem x) (Problem y) ∧ ¬ Reduces (Problem y) (Problem x) := by
  obtain ⟨A,D,a,d,f,g⟩ := History.injury second
  obtain ⟨u,s⟩ := between a d f g
  obtain ⟨v,t⟩ := between d a g f
  obtain ⟨x,p,j,b,c⟩ := inside u s
  obtain ⟨y,q,k,e,r⟩ := inside v t
  refine ⟨x,y,p,q,j,k,fun z => ?_,fun z => ?_⟩
  · obtain ⟨i,w⟩ := index (((rightJoin _ _).trans b).trans (z.trans r)).2
    exact f i w
  · obtain ⟨i,w⟩ := index (((rightJoin _ _).trans e).trans (z.trans c)).2
    exact g i w

end TLCA18.PathOracle
