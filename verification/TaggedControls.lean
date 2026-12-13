import TaggedData

/-! Examples for all three possible rows and two consequences for
the degrees outside the lower cone. -/
namespace TLCA18.Tagged
open Interaction T Index Degree Oracle

theorem examples :
    ∃ s : Store,
      (AnswerX s.m (s.body (pair 0 0)) ∧ AnswerX s.m (s.body (pair 1 0))) ∧
      EqX s.m (s.m.term (pair 0 0)) (s.m.term (pair 1 0)) ∧
      ¬ EqX s.m (s.m.term (pair 0 1)) (s.m.term (pair 1 1)) ∧
      (¬ AnswerX s.m (s.body (pair 0 2)) ∧ ¬ AnswerX s.m (s.body (pair 1 2))) ∧
      EqX s.m (s.m.term (pair 0 2)) (s.m.term (pair 1 2)) := by
  have e : CE second (fun i => i = 0) :=
    ce_iff.mpr ((basic (P.self.test (P.const 0))).congr fun _ => by simp)
  have d : CE second (fun i => i = 0 ∨ i = 1) :=
    ce_iff.mpr ((basic ((P.self.test (P.const 0)).disj
      (P.self.test (P.const 1)))).congr fun _ => by simp)
  obtain ⟨s,x⟩ := supply (dataCE d e)
  have u (n) := cells (i := pair 0 n) (j := pair 1 n) (by simp) s
  exact ⟨s,by simp [u,x,data]⟩

theorem markerControl (s : Store) (i : Nat) :
    Clean (s.body i) ∧ ¬ Clean (s.m.term i) ∧
    ∀ k t, Red (s.m.term i) t → ¬ Marker (k+1) t :=
  ⟨s.clean i,fun h => h .refl (zeroMark (s := s) (i := i) .refl),
   fun _ _ d => noInner d⟩

theorem withFirst {U} (d : Divergent.Difference second U) :
    Divergent.Difference second (plus (jump zero) U) := by
  obtain ⟨A,D,a,b,r⟩ := d
  have k : CE second (jump zero) := (jumpStrict _).1.1
  have z : CE second zero :=
    ce_iff.mpr ((basic (P.const false)).congr fun _ => by simp [zero])
  refine ⟨_,_,k.combine a,z.combine b,fun n => ?_⟩
  by_cases h : L n = 0 <;> simp [plus,h,zero,r]

theorem subdegree {F} (h : Divergent.Projects F) (d : ¬ Reduces F second) :
    ∃ U, Reduces (jump zero) U ∧ Divergent.Difference second U ∧
      Reduces U F ∧ ¬ Reduces U second := by
  obtain ⟨U,a,b,c⟩ := h.below d
  exact ⟨_,leftJoin _ _,withFirst a,h.1.combine b,fun v => c ((rightJoin _ _).trans v)⟩

end TLCA18.Tagged
