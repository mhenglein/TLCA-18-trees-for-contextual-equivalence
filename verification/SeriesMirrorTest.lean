import SeriesMirror

/-! Frame payloads may change under the simulation. The neutral
header and the entire clock are rigid, and the new payloads are
connected by the raw path relation. -/
namespace TLCA18.Series
open Interaction T Index Ber Degree Realizer Complexity

namespace Mirror
variable {w : System} {b : Twin w} {p q r t : T} {n k : Nat}

theorem tapeLambda (h : Red (b.A n) p) : CanLam p :=
  CanLam.forward h ⟨_,(b.left.step n).red⟩

theorem noNormal (h : Red (b.A n) p) (d : Normal p) : False := by
  obtain ⟨_,a⟩ := tapeLambda h
  obtain rfl := d.rigid a
  obtain ⟨x,y,rfl,f,_⟩ := tapeBody b.left h
  cases d with
  | lam s =>
    cases s with
    | app _ g _ =>
      cases g with
      | app _ _ v =>
        exact atomDark (f.closed (b.cells n).lc)
          (fun c => (b.cells n).left (CanLam.back f c)) ⟨_,.refl,v.weak⟩

theorem noClock (h : Red (b.A n) (Complexity.clock k)) : False := by
  obtain ⟨_,d,e⟩ := h.join (b.left.step n).red
  obtain ⟨j,_,rfl⟩ := clockRed d
  cases j with
  | zero =>
    obtain ⟨_,eq,_⟩ := e.lam_inv
    cases eq
  | succ j =>
    obtain ⟨x,y,eq,_,_⟩ := tapeBody b.left (p := Complexity.clock j) (h.trans d)
    cases j <;> cases eq

theorem rigid (h : Mirror b p q) (d : Normal p) : q = p := by
  induction h with
  | var => rfl
  | lam _ ih => cases d with | lam v => rw [ih v]
  | app _ _ l r => cases d with | app _ x y => rw [l x,r y]
  | cell n a _ =>
    exact (atomDark (a.closed (b.cells n).lc)
      (fun c => (b.cells n).left (CanLam.back a c)) ⟨_,.refl,d.weak⟩).elim
  | tape _ a _ => exact (noNormal a d).elim

theorem parts (h : Mirror b (p ⬝ q) t) (z : Neutral p) :
    ∃ u v, t = u ⬝ v ∧ Mirror b p u ∧ Mirror b q v := by
  cases h with
  | app x y => exact ⟨_,_,rfl,x,y⟩
  | cell n a _ =>
    exact (atomDark (a.closed (b.cells n).lc)
      (fun c => (b.cells n).left (CanLam.back a c)) ⟨_,.refl,.inl (.app z)⟩).elim
  | tape _ a _ => exact ((app_not_lam z.noLam) (tapeLambda a)).elim

theorem clock (h : Mirror b (Complexity.clock k) q) : q = Complexity.clock k := by
  induction k generalizing q with
  | zero =>
    change Mirror b (beastBody ⬝ beastBody) q at h
    have v : Normal beastBody := .lam (.lam (.app (.var _) (.var _) (.var _)))
    cases h with
    | app x y => rw [x.rigid v,y.rigid v]; rfl
    | cell n d => exact ((b.cells n).left ⟨_,d.trans unfold_beast.red⟩).elim
    | tape n d => exact (noClock (k := 0) d).elim
  | succ k ih =>
    change Mirror b (.lam (Complexity.clock k)) q at h
    cases h with
    | lam x => exact congrArg T.lam (ih x)
    | cell n d => exact ((b.cells n).left ⟨_,d⟩).elim
    | tape n d => exact (noClock (k := k+1) d).elim

theorem pass (h : Mirror b p q) (x : parameter w p) : Reaches (parameter w) q := by
  rcases inspectX x with rfl|⟨_,_,_,_,_,rfl,d⟩
  · exact ⟨q,.refl,.inl (h.rigid (show Normal Interaction.ident from .lam (.var 0)))⟩
  obtain ⟨_,_,rfl,s,v⟩ := h.parts (.app (.app (.app (.var _))))
  obtain ⟨_,_,rfl,s,u⟩ := s.parts (.app (.app (.var _)))
  obtain ⟨_,_,rfl,s,c⟩ := s.parts (.app (.var _))
  rw [c.clock,s.rigid (.app (.var _) (.var _) (.var _))]
  exact frameX.mpr (u.connected.symm.trans (d.trans v.connected))

end Mirror
end TLCA18.Series
