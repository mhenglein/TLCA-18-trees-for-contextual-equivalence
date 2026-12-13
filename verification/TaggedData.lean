import TaggedCompare

/-! A and A ∩ D are both enumerable in the second jump. We query
only their difference, which may decide neither component. -/
namespace TLCA18.Tagged
open Interaction T Index Degree Oracle

variable {A D F : Pred}

def data (A D : Pred) : Pred := fun z => A (R z) ∧ (L z = 0 ∨ D (R z))

theorem dataCE (a : CE second A) (b : CE second D) : CE second (data A D) := by
  have z : Semi second (fun z => L z = 0) :=
    (basic (P.self.leftN.test (P.const 0))).congr (fun _ => by simp)
  exact ce_iff.mpr (((ce_iff.mp a).comp P.self.rightN).and
    (z.or ((ce_iff.mp b).comp P.self.rightN)))

theorem supply {P₀ : Pred} (h : CE second P₀) :
    ∃ s : Store, ∀ i, AnswerX s.m (s.body i) ↔ P₀ i := by
  obtain ⟨m,hM,k⟩ := Index.normal₃.mp (sigmaThree h)
  let G : Ber.Matrix₄ := markMatrix m
  have hG : Ber.TablePR G := markMatrixP hM
  obtain ⟨f,a,downH⟩ := Ber.realTriple
    (f := fun n i => Ber.down (Ber.depth (G n i))) (Ber.downP hG)
  obtain ⟨g,b,riseH⟩ := Ber.realTriple
    (f := fun n i => Ber.rise (Ber.depth (G n i))) (Ber.riseP hG)
  obtain ⟨w,c,u⟩ := Realizer.Real.succ
  let body := markTerm f g w
  have dark (i : Nat) : ¬ CanLam (body i) := (Ber.activeRow a b c u downH riseH i 0).2.1
  have clean (i : Nat) : Clean (body i) := cleanRow a b c u downH riseH i 0
  let bank : Bank :=
    ⟨fun i => body i ⬝ label i, (markTermP f g w).app labelP,
      fun n => (markTermClosed a b c u n).app (Labels.numeralClosed _),
      fun n => app_not_lam (dark n)⟩
  refine ⟨⟨bank,body,markTermP f g w,clean,dark,fun _ => rfl⟩,fun n => ?_⟩
  have t : AnswerX bank (body n) ↔ Ber.good (G n 0) :=
    (Ber.activeRow a b c u downH riseH n 0).2.2 _ (identity bank)
  have e : (¬ Levels.TrueRows (m n)) ↔ P₀ n :=
    (not_congr (k n).symm).trans Classical.not_not
  exact t.trans ((markGood (F := m) (n := n)).trans e)

theorem fromDifference (h : Divergent.Difference second F) : ∃ s : Store, Reads s F := by
  obtain ⟨A,D,a,d,r⟩ := h
  obtain ⟨s,k⟩ := supply (dataCE a d)
  refine ⟨s,fun i j g => ?_⟩
  rw [k,k,r]
  by_cases x : L i = 0 <;> by_cases y : L j = 0 <;>
    by_cases b : A (R j) <;> by_cases t : D (R j) <;>
    simp [opposite,data,g,x,y,b,t]

theorem realize (a : Reduces (jump zero) F) (d : Divergent.Difference second F) :
    ∃ x : T → Bool, P x ∧ ManyOne F (neg (Problem x)) ∧ Reduces (Problem x) F := by
  obtain ⟨s,h⟩ := fromDifference d
  refine ⟨decideX s.m,decideXP _,?_⟩
  rw [transfer]
  exact ⟨lower h,upper h a⟩

theorem easy {B : Pred} (a : CE B F) : Divergent.Difference B F := by
  have z : CE B zero := ce_iff.mpr ((basic (P.const false)).congr fun _ => by simp [zero])
  exact ⟨_,_,a,z,fun _ => by simp [zero]⟩

end TLCA18.Tagged
