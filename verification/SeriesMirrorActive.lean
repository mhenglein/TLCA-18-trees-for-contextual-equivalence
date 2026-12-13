import SeriesMirrorTest

/-! Agreement for arbitrary named contexts follows from the
simulation of reductions and the transfer of frame membership. -/
namespace TLCA18.Series
open Interaction T Index Ber Degree

namespace Mirror
variable {w : System} {b : Twin w} {p q r t : T}

theorem can (h : Mirror b p q) : CanLam p → CanLam q := by
  rintro ⟨_,e⟩
  obtain ⟨_,d,x⟩ := h.red e
  obtain ⟨_,a,_⟩ := x.expose
  exact ⟨_,d.trans a⟩

theorem top (h : Mirror b p q) : Top p → Top q := by
  rintro ⟨_,e,g⟩
  obtain ⟨_,d,x⟩ := h.red e
  apply (top_red d).mpr
  cases x with
  | var | lam => exact ⟨_,.refl,trivial⟩
  | app a _ => exact ⟨_,.refl,fun y => g (a.symm.can y)⟩
  | cell n a c => exact (top_red c).mp ((b.cells n).top.mp ((top_red a).mpr ⟨_,.refl,g⟩))
  | tape n _ c =>
    obtain ⟨_,r⟩ := tapeLambda (b := b.flip) c
    exact ⟨_,r,trivial⟩

theorem active (h : Mirror b p q) (a : Active (parameter w) p) : AnswerX w q := by
  induction a generalizing q with
  | root d =>
    exact ⟨_,.refl,.root (root_iff.mpr fun k => root_iff.mp d (h.symm.top k))⟩
  | app a x ih =>
    cases h with
    | app f g =>
      obtain ⟨_,r,u⟩ := ih f
      obtain ⟨_,s,v⟩ := g.pass x
      exact ⟨_,r.app s,.app u v⟩
    | cell n d e =>
      exact (betaX e).mp ((b.cells n).obs.mp ((betaX d).mpr ⟨_,.refl,.app a x⟩))
    | tape _ d => exact ((app_not_lam a.noLam) (tapeLambda d)).elim

theorem transfer (h : Mirror b p q) (a : AnswerX w p) : AnswerX w q := by
  obtain ⟨_,r,x⟩ := a
  obtain ⟨_,d,y⟩ := h.red r
  exact (betaX d).mpr (y.active x)

theorem context (h : Mirror b p q) : EqX w p q := by
  apply (named_equiv (.active (parameter w))).mpr
  exact fun C => ⟨(h.fill C id).transfer,(h.fill C id).symm.transfer⟩

end Mirror

theorem tapeEq {w : System} {A B C D : Nat → T} (a : Tape A B) (c : Tape C D)
    (v : ∀ i, Cell (AnswerX w) (B i) (D i))
    (b : ∀ i, Route w allow (B i) (D i)) (h : ∀ i, Route w allow (A i) (C i)) :
    EqX w (A 0) (C 0) :=
  Mirror.context (b := ⟨A,B,C,D,a,c,v,b,h⟩) (.tape 0 .refl .refl)

end TLCA18.Series
