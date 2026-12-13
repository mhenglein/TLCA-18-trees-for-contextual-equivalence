import ApplicationTest
import IndexSets

namespace TLCA18.Index
open Interaction T Classification Levels

theorem numerical_upper {f : Stage} (h : Staged f) :
    Normal₃ (fun e => Recovers (Lang f e)) := by
  have eq (e : Nat) : Recovers (Lang f e) ↔
      Returns (Lang f e) ∧ TrueRows (separateAt f e) := by
    rw [applications]
    apply and_congr_right
    intro _
    constructor
    · intro sep d
      exact compare_iff.mpr (sep _ _)
    · intro all p q
      have a := all (pair (code p) (code q))
      simp only [separateAt,left,right,recover] at a
      exact compare_iff.mp a
  simp only [eq]
  exact (returnsBound h).lift.and ⟨_,separatePR h,fun _ => Iff.rfl⟩

namespace Numbering
variable (D : Numbering)

theorem enumerable_bound : Normal₃ D.RecoversAt := by
  have r := numerical_upper D.positive_staged
  simp only [D.lang] at r
  exact r

theorem recovery_bound : Pi₃ D.Recovery :=
  normal₃.mpr (D.decider_bound.lift.and D.enumerable_bound)

/-- Every source reduces to the total-decider index set. All outputs
also satisfy return and have primitive recursive membership. -/
theorem recovery_hard {S : Nat → Prop} (h : Pi₃ S) :
    ∃ g, PR g ∧ ∀ n, D.Good (g n) ∧ (S n ↔ D.Recovery (g n)) := by
  obtain ⟨g,k,r⟩ := D.hard₃ h
  exact ⟨g,k,fun n => ⟨(r n).1, (r n).2.trans ⟨fun a => ⟨(r n).1.1,a⟩,And.right⟩⟩⟩

theorem recovery_complete : Complete₃ D.Recovery := by
  refine ⟨D.recovery_bound,fun _ h => ?_⟩
  obtain ⟨g,k,r⟩ := D.recovery_hard h
  exact ⟨g,k.computable,fun n => (r n).2⟩

theorem enumerable_complete : Complete₃ D.RecoversAt := by
  refine ⟨normal₃.mpr D.enumerable_bound,fun _ h => ?_⟩
  obtain ⟨g,k,r⟩ := D.hard₃ h
  exact ⟨g,k.computable,fun n => (r n).2⟩

/-- A second lower bound starts directly from termination on every
input. Pair the candidate output with a time witnessing that output. -/
def HaltsEverywhere (e : Nat) := ∀ x, ∃ y, Answers D.sim e x y

theorem halting_bound : Pi₂ D.HaltsEverywhere := by
  apply normal₂.mpr
  refine ⟨fun e x z => decide (D.sim e x (R z) = L z + 1),?_,fun e => ?_⟩
  · exact (D.simulate P.self.fst P.self.snd.fst P.self.snd.snd.rightN).test
      (P.self.snd.snd.leftN.plus (P.const 1))
  · constructor
    · intro h x
      obtain ⟨y,t,k⟩ := h x
      exact ⟨pair y t,by simp [k]⟩
    · intro h x
      obtain ⟨z,k⟩ := h x
      exact ⟨L z,R z,of_decide_eq_true k⟩

theorem totality_reduction :
    ∃ g, PR g ∧ ∀ e, D.Decider (g e) ∧ D.Primitive (g e) ∧
      (D.HaltsEverywhere e ↔ D.Return (g e)) ∧
      (D.HaltsEverywhere e ↔ D.Recovery (g e)) := by
  obtain ⟨g,k,h⟩ := D.hard₂ D.halting_bound
  refine ⟨g,k,fun e => ?_⟩
  obtain ⟨a,b,c,d⟩ := h e
  refine ⟨a,b,d.trans ⟨fun r => ⟨a,r⟩,And.right⟩,d.trans ?_⟩
  exact ⟨fun r => ⟨a,(classify _).mpr ⟨r,c⟩⟩,fun r => (classify _).mp r.2 |>.1⟩

theorem positive_control : ∃ i, D.Good i ∧ D.Recovery i := by
  have tr : Pi₃ (fun _ => True) :=
    normal₃.mpr ⟨fun _ _ _ _ => true,P.const true,fun _ => ⟨fun _ _ => ⟨0,fun _ => rfl⟩,fun _ => trivial⟩⟩
  obtain ⟨g,_,h⟩ := D.recovery_hard tr
  exact ⟨g 0,(h 0).1,(h 0).2.mp trivial⟩

theorem negative_control : ∃ i, D.Good i ∧ ¬ D.RecoversAt i := by
  have fl : Pi₃ (fun _ => False) :=
    normal₃.mpr ⟨fun _ _ _ _ => false,P.const false,fun _ => ⟨False.elim,fun h => by
      obtain ⟨_,g⟩ := h 0; exact Bool.false_ne_true (g 0)⟩⟩
  obtain ⟨g,_,h⟩ := D.hard₃ fl
  exact ⟨g 0,(h 0).1,fun u => (h 0).2.mpr u⟩

end Numbering
end TLCA18.Index
