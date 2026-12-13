import HitTwin

/-! If the observation changes under one exchange, a cell from
that row is exposed. Both endpoints see the same position. -/
namespace TLCA18.Hits
open Interaction T Index Ber Degree Series Ribbon

abbrev Answer (s : Store) := Hits.AnswerX (system s)
abbrev Allowed (s : Store) := Hits.parameter (system s)
abbrev Connected (s : Store) := Route (system s) allow

def Aligned (s : Store) (e : Nat) (b : Twin (system s)) :=
  ∀ n, ∃ i j, R i = R j ∧ L (R i) = e ∧ b.B n = cell s i ∧ b.D n = cell s j

def Exposed (s : Store) (i : Nat) (p : T) :=
  ∃ t l, Red (cell s i) t ∧ (∀ a ∈ l, Allowed s a) ∧ Red p (markSpine t l)

def Pivot (s : Store) (e : Nat) (p q : T) :=
  ∃ i j, R i = R j ∧ L (R i) = e ∧ Exposed s i p ∧ Exposed s j q

variable {s : Store} {b : Twin (system s)} {i j e n : Nat} {p q r t u v : T}

theorem aligned (s e) : Aligned s e (matching s e) := by
  intro k
  exact ⟨pair 0 (pair e k),pair 1 (pair e k),by simp,by simp,rfl,rfl⟩

theorem Aligned.flip (g : Aligned s e b) : Aligned s e b.flip := by
  intro k
  obtain ⟨i,j,d,a,x,y⟩ := g k
  exact ⟨j,i,d.symm,d ▸ a,y,x⟩

theorem Exposed.base (d : Red (cell s i) p) : Exposed s i p :=
  ⟨_,[],d,by simp,.refl⟩

theorem Exposed.back (d : Red p q) (h : Exposed s i q) : Exposed s i p := by
  obtain ⟨_,_,r,a,f⟩ := h
  exact ⟨_,_,r,a,d.trans f⟩

theorem Exposed.push (h : Exposed s i p)
    (a : Reaches (Allowed s) q) : Exposed s i (p ⬝ q) := by
  obtain ⟨_,l,d,g,r⟩ := h
  obtain ⟨v,f,x⟩ := a
  exact ⟨_,v::l,d,by simpa using And.intro x g,by simpa [markSpine] using r.app f⟩

theorem Pivot.flip (a : Pivot s e p q) : Pivot s e q p := by
  obtain ⟨i,j,d,c,x,y⟩ := a
  exact ⟨j,i,d.symm,d ▸ c,y,x⟩

theorem pivotActive (g : Aligned s e b) (h : Mirror b p q)
    (a : Active (Allowed s) p) (no : ¬ Answer s q) : Pivot s e p q := by
  induction a generalizing q with
  | root z =>
    have top : Top q := Classical.byContradiction fun k =>
      no ⟨_,.refl,.root (root_iff.mpr k)⟩
    exact (root_iff.mp z (h.symm.top top)).elim
  | app a x ih =>
    cases h with
    | cell n d f =>
      obtain ⟨i,j,l,t,u,v⟩ := g n
      exact ⟨i,j,l,t,.base (u ▸ d),.base (v ▸ f)⟩
    | tape _ d => exact ((app_not_lam a.noLam) (Mirror.tapeLambda d)).elim
    | @app _ z _ _ f v =>
      have y := pass v x
      have bad : ¬ Answer s z := by
        rintro ⟨_,r,t⟩
        obtain ⟨_,d,k⟩ := y
        exact no ⟨_,r.app d,.app t k⟩
      obtain ⟨i,j,l,t,c,d⟩ := ih f bad
      exact ⟨i,j,l,t,c.push ⟨_,.refl,x⟩,d.push y⟩

theorem change (g : Aligned s e b) (h : Mirror b p q)
    (a : Answer s p) (no : ¬ Answer s q) : Pivot s e p q := by
  obtain ⟨_,r,u⟩ := a
  obtain ⟨_,d,v⟩ := h.red r
  obtain ⟨i,j,l,t,x,y⟩ := pivotActive g v u (fun x => no ((betaX d).mpr x))
  exact ⟨i,j,l,t,x.back r,y.back d⟩

theorem pivot (g : Aligned s e b) (h : Mirror b p q)
    (z : ¬ (Answer s p ↔ Answer s q)) : Pivot s e p q := by
  by_cases x : Answer s p
  · exact change g h x (fun a => z ⟨fun _ => a,fun _ => x⟩)
  · exact (change g.flip h.symm (Classical.byContradiction fun c =>
      z ⟨fun a => (x a).elim,fun a => (c a).elim⟩) x).flip

end TLCA18.Hits
