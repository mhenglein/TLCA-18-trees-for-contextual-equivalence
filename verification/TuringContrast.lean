import TuringResult

/-! The earlier many-one construction has exactly the lower Turing degree. -/
namespace TLCA18.Oracle
open Index

theorem secondComplement : Pi₂ (neg second) := by
  obtain ⟨V,g,h⟩ := lower (jumpCE (jump zero)) (jumpCE zero)
  obtain ⟨f,a,b⟩ := ground g
  refine normal₂.mpr ⟨fun n i j => f (pair n i,j),?_,fun n => ?_⟩
  · exact a.comp ((P.self.fst.pairing P.self.snd.fst).mk P.self.snd.snd)
  · simp [neg,second,h,b,Complexity.Total]

theorem complementCE {S : Pred} (h : Pi₃ S) : CE second (neg S) := by
  obtain ⟨f,p,r⟩ := normal₃.mp h
  let row : Pred := fun n => ∀ j, ∃ k, !(f (L n) (R n) j k) = true
  have d : Pi₂ row := by
    refine normal₂.mpr ⟨fun n j k => !f (L n) (R n) j k,?_,fun _ => Iff.rfl⟩
    exact (p.applyAt P.self.fst.leftN P.self.fst.rightN P.self.snd.fst P.self.snd.snd).neg
  apply ce_iff.mpr
  apply (project (q := fun n i => row (pair n i))
    ((ce_iff.mp (piTwo d).1).comp (P.self.fst.pairing P.self.snd))).congr
  intro x
  simp [row,neg,r,Levels.TrueRows]

theorem doubleBound {U S : Pred} (c : Complete₂ S) (h : ManyOne S U)
    (a : Pi₃ U) (b : Pi₃ (neg U)) : Reduces second U ∧ Reduces U second := by
  have q := (ofManyOne (c.2 _ secondComplement)).trans (ofManyOne h)
  have z (V) : neg (neg V) = V := by funext n; simp [neg]
  exact ⟨z second ▸ q.flip,z U ▸ complementCE b,complementCE a⟩

end TLCA18.Oracle
