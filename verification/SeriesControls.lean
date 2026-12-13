import SeriesResult
import UniqueControls

/-! Both outcomes for a single parameter, including a later
agreement once the only mismatch has been passed. -/
namespace TLCA18.Series
open Interaction T Index Ber Degree Oracle UniqueRows

theorem testRows :
    ∃ s : Supply sample, let w := s.system
      EqX w (w.tape 0 0 0) (w.tape 1 0 0) ∧
      ¬ EqX w (w.tape 0 1 0) (w.tape 1 1 0) ∧
      EqX w (w.tape 0 1 2) (w.tape 1 1 2) := by
  obtain ⟨s,_⟩ := supply (sampleCost second).1 (sampleCost second)
  have h := safety s
  have a := h 0 0 ((bit_true _).mpr (absent.2 0))
  have b := h 1 2 ((bit_true _).mpr competing.2.2.2.2.2)
  refine ⟨s,a.2.2,?_,b.2.2⟩
  intro eq
  have d := (startEq s.runs s.marks h
    (F := fun i => ∃ k, ¬ sample (pair i k)) (fun _ => Iff.rfl) 1).mp eq
  exact d ⟨1,competing.1⟩

theorem firstPosition :
    winner (fun _ => False) (pair 0 0) ∧
    ¬ clearFrom (fun _ => False) (pair 0 0) ∧ clearFrom (fun _ => False) (pair 0 1) := by
  have h : winner (fun _ => False) (pair 0 0) := by simp [winner,earlier]
  refine ⟨h,fun d => clear_iff.mp d _ (Nat.le_refl _) h,clear_iff.mpr ?_⟩
  intro k d e
  have := unique h e
  omega

/-- Neither strictness nor a proper upper bound is needed. -/
theorem extremes :
    TwoSteps second second ∧ TwoSteps second (jump third) ∧
    ¬ Reduces (jump third) second := by
  have x := Reduces.refl second
  have y := (jumpStrict second).1
  have z := jumpStrict third
  exact ⟨⟨second,x,x.1,x,x.1⟩,⟨third,y,jumpCE second,z.1,jumpCE third⟩,
    fun h => z.2 (h.trans y)⟩

end TLCA18.Series
