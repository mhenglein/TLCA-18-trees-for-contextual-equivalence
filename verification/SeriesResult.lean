import SeriesTapes
import SeriesMirrorActive

/-! The congruence on which the clocked tests are based contains
all tape exchanges. Safety is required only for agreeing tails. -/
namespace TLCA18.Series
open Interaction T Index Ber Degree Oracle UniqueRows

variable {D F : Pred}

theorem safety (s : Supply D) : Safe s.system (answersAt (clearFrom D)) := by
  intro i k h
  have u := (bit_true _).mp h
  have a := s.runs 0 i
  have b := s.runs 1 i
  exact ⟨a.closed k,b.closed k,
    tapeEq (w := s.system) (later a k) (later b k) (s.cells u)
      (fun n => routeCells _ i (k+n)) (fun n => routeTapes _ i (k+n))⟩

theorem ofRows (base : Reduces second F) (h : Rows second F) :
    ∃ x : T → Bool, P x ∧ ManyOne F (neg (Problem x)) ∧ Reduces (Problem x) F := by
  obtain ⟨D,a,d,r⟩ := h
  obtain ⟨s,b⟩ := supply a d
  rw [← s.observed] at b
  exact ⟨decideX s.system,decideXP _,compareAll s.runs s.marks (safety s) r base d b⟩

theorem realize (h : TwoSteps second F) :
    ∃ x : T → Bool, P x ∧ ManyOne F (neg (Problem x)) ∧ Reduces (Problem x) F := by
  have d : Reduces second F := by
    obtain ⟨_,u,_,v,_⟩ := h
    exact u.trans v
  exact ofRows d (rows (ofTwoSteps h) d)

end TLCA18.Series
