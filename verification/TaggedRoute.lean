import TaggedSpine

/-! Only replace cells within one group. The administrative indices
of beta edges can both be set to zero. -/
namespace TLCA18.Tagged
open Interaction T Index Ber Degree

def grouped (e : Edge) := decide (R (a e) = R (b e))
def cert (m : Bank) (p q : T) (l : Path) := check m p q l && l.all grouped
def Across (m : Bank) (p q : T) := ∃ l, cert m p q l = true

variable {m : Bank} {p q t u v : T} {e : Edge} {l : Path} {i j : Nat}

theorem empty : cert m p q [] = true ↔ q = p := by simp [cert]

theorem more : cert m p q (e::l) = true ↔
    src e = p ∧ Degree.valid m e = true ∧ R (a e) = R (b e) ∧ cert m (dst e) q l = true := by
  simp only [cert,Bool.and_eq_true,cons,List.all_cons,grouped,decide_eq_true_eq]
  exact ⟨fun ⟨⟨x,y,z⟩,w,t⟩ => ⟨x,y,w,z,t⟩, fun ⟨x,y,w,z,t⟩ => ⟨⟨x,y,z⟩,w,t⟩⟩

theorem certP (m : Bank) : P (fun z : T × T × Path => cert m z.1 z.2.1 z.2.2) := by
  refine (checkP m).conj (P.self.snd.snd.all ?_)
  exact P.self.snd.snd.snd.fst.rightN.test P.self.snd.snd.snd.snd.fst.rightN

namespace Across

theorem refl (p) : Across m p p := ⟨[],empty.mpr rfl⟩

theorem step (v : Degree.valid m e = true) (g : R (a e) = R (b e)) : Across m (src e) (dst e) :=
  ⟨[e],more.mpr ⟨rfl,v,g,empty.mpr rfl⟩⟩

theorem trans (h : Across m p q) (k : Across m q t) : Across m p t := by
  obtain ⟨l,x⟩ := h
  obtain ⟨r,y⟩ := k
  refine ⟨l ++ r,?_⟩
  induction l generalizing p with
  | nil => cases empty.mp x; exact y
  | cons e l ih =>
    obtain ⟨u,v,w,z⟩ := more.mp x
    exact more.mpr ⟨u,v,w,ih z⟩

theorem fold {r : T → T → Prop} (z : ∀ p, r p p)
    (f : ∀ e, Degree.valid m e = true → R (a e) = R (b e) → ∀ t, r (dst e) t → r (src e) t)
    (h : Across m p q) : r p q := by
  obtain ⟨l,x⟩ := h
  induction l generalizing p with
  | nil => cases empty.mp x; apply z
  | cons e l ih =>
    obtain ⟨rfl,v,w,k⟩ := more.mp x
    exact f e v w _ (ih k)

theorem beta (h : Red p q) : Across m p q ∧ Across m q p := by
  obtain ⟨k,d⟩ := wave_complete h
  exact ⟨step (e := (p,q,0,0,k,[])) (by simp [Degree.valid,dst,src,d]) rfl,
    step (e := (q,p,0,0,k,[])) (by simp [Degree.valid,dst,src,d]) rfl⟩

theorem tag (m : Bank) (g : R i = R j) (l : Frames) :
    Across m (lit l (m.term i)) (lit l (m.term j)) :=
  step (e := (lit l (m.term i),lit l (m.term j),i,j,0,l)) (by simp [Degree.valid,marked,src,dst,a,b]) g

theorem symm (h : Across m p q) : Across m q p := by
  refine fold (r := fun u v => Across m v u) refl ?_ h
  intro e he g t ht
  apply ht.trans
  rcases readEdge he with ⟨x,y⟩|d|d
  · rw [x,y]; exact tag _ g.symm _
  · exact (beta d).2
  · exact (beta d).1

theorem frame (h : Across m p q) (k : Nat × T) : Across m (Ber.frame k p) (Ber.frame k q) := by
  have r {u v} (d : Red u v) : Red (Ber.frame k u) (Ber.frame k v) := by
    unfold Ber.frame
    split
    · exact d.left _
    split
    · exact d.right _
    exact d.lam
  refine fold (r := fun u v => Across m (Ber.frame k u) (Ber.frame k v)) (fun _ => refl _) ?_ h
  intro e he g t ht
  refine trans ?_ ht
  rcases readEdge he with ⟨x,y⟩|d|d
  · rw [x,y]; exact tag _ g (k :: _)
  · exact (beta (r d)).1
  · exact (beta (r d)).2

theorem lam (h : Across m p q) : Across m (.lam p) (.lam q) := h.frame (2,ident)
theorem app (h : Across m p q) (g : Across m u v) : Across m (p ⬝ u) (q ⬝ v) :=
  trans (q := q ⬝ u) (h.frame (0,u)) (g.frame (1,q))

end Across

theorem linkRoute (g : R i = R j) (h : Link m i j p q) : Across m p q := by
  induction h with
  | var => exact .refl _
  | lam _ x => exact x.lam
  | app _ _ x y => exact x.app y
  | mark d e => exact (Across.beta d).2.trans ((Across.tag m g []).trans (Across.beta e).1)

end TLCA18.Tagged
