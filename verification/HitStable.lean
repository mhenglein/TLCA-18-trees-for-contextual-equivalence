import HitExposure

/-! Labels are read at the two innermost permanent positive numerals.
Following a raw path from a clean body cannot change its answer. -/
namespace TLCA18.Hits
open Interaction T Index Ber Degree Series Ribbon
open Tagged (Marker Clean)
variable {s : Store} {b : Twin (system s)} {i j k e g n : Nat} {p q r t u v : T}

theorem wrap (h : Mirror b p q) (l : Frames) : Mirror b (lit l p) (lit l q) := by
  induction l with
  | nil => exact h
  | cons k _ ih =>
    change Mirror b (Ber.frame k _) (Ber.frame k _)
    unfold Ber.frame
    split
    · exact .app ih (.refl _)
    split
    · exact .app (.refl _) ih
    exact .lam ih

theorem edge {d : Edge} (h : stepOK (system s) allow d = true) :
    Red (src d) (dst d) ∨ Red (dst d) (src d) ∨
    ∃ b : Twin (system s), Aligned s (L (a d)) b ∧ Mirror b (src d) (dst d) := by
  rcases Bool.or_eq_true_iff.mp h with f|v
  · rcases readEdge f with ⟨x,y⟩|r|r
    · rw [x,y]; exact .inl .refl
    · exact .inl r
    · exact .inr (.inl r)
  right; right
  have z : Mirror (matching s (L (a d))) (endAt (system s) 0 d) (endAt (system s) 1 d) :=
    wrap (.tape (R (a d)) .refl .refl) _
  simp only [allow,exchange,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
  rcases v.2 with ⟨x,y⟩|⟨x,y⟩
  · rw [x,y]; exact ⟨_,aligned _ _,z⟩
  · rw [x,y]; exact ⟨_,(aligned _ _).flip,z.symm⟩

theorem decorateRed (d : ¬ CanLam t) (h : Red (decorate g t) p) :
    ∃ u, p = decorate g u ∧ Red t u := by
  obtain ⟨_,_,rfl,a,c⟩ := h.app_inv (app_not_lam d)
  obtain ⟨u,_,rfl,f,v⟩ := a.app_inv d
  rw [(Labels.numeralNormal _).rigid c,(Labels.numeralNormal _).rigid v]
  exact ⟨_,rfl,f⟩

theorem mark (g) (d : ¬ CanLam t) : Marker 1 (decorate g t) :=
  .push (.tag _ d)

theorem labeled (h : Red (cell s i) p) : Marker 1 p := by
  obtain ⟨_,rfl,f⟩ := decorateRed (s.dark i) h
  exact mark _ fun a => s.dark _ (CanLam.back f a)

theorem noDeeper (h : Red (cell s i) p) (u : Marker (k+2) p) : False := by
  obtain ⟨_,rfl,f⟩ := decorateRed (s.dark i) h
  cases u with
  | push a => cases a with
    | push w => exact s.clean _ f w

theorem transport (y : Aligned s e b) (h : Mirror b p q) (d : Marker k p) :
    ∃ m, Marker m q := by
  induction d generalizing q with
  | tag n d =>
    cases h with
    | cell n _ f =>
      obtain ⟨_,j,_,_,_,w⟩ := y n
      exact ⟨_,labeled (i := j) (s := s) (w ▸ f)⟩
    | tape n a => exact ((app_not_lam d) (Mirror.tapeLambda a)).elim
    | app a h =>
      rw [h.rigid (Labels.numeralNormal _)]
      exact ⟨_,.tag n (fun z => d (a.symm.can z))⟩
  | push d ih =>
    cases h with
    | cell n _ f =>
      obtain ⟨_,j,_,_,_,w⟩ := y n
      exact ⟨_,labeled (i := j) (s := s) (w ▸ f)⟩
    | tape n a => exact ((app_not_lam d.noLam) (Mirror.tapeLambda a)).elim
    | app a _ =>
      obtain ⟨_,v⟩ := ih a
      exact ⟨_,.push v⟩

theorem cleanStep (y : Aligned s e b) (h : Mirror b p q) (c : Clean p) : Clean q := by
  intro k a r m
  obtain ⟨_,u,v⟩ := h.symm.red r
  obtain ⟨_,z⟩ := transport y.flip v m
  exact c u z

theorem markList (l : List T) (m : Marker k t) : Marker (k+l.length) (markSpine t l) := by
  induction l with
  | nil => exact m
  | cons _ _ ih => exact .push ih

theorem cleanAnswer (y : Aligned s e b) (h : Mirror b p q) (c : Clean p) :
    Answer s p ↔ Answer s q := by
  apply Classical.byContradiction
  intro no
  obtain ⟨_,_,_,_,⟨_,l,d,_,r⟩,_⟩ := pivot y h no
  exact c r (markList l (labeled d))

def Body (s : Store) (i : Nat) (t : T) :=
  Clean t ∧ ¬ CanLam t ∧ (Answer s (s.body i) ↔ Answer s t)

theorem along (h : Connected s (s.body i) t) : Body s i t := by
  obtain ⟨l,x⟩ := h
  suffices d : ∀ p, acceptsPath (system s) allow p t l = true → Body s i p → Body s i t from
    d _ x ⟨s.clean _,s.dark _,Iff.rfl⟩
  clear x
  induction l with
  | nil => intro p d; cases Series.empty.mp d; exact id
  | cons _ _ ih =>
    intro p v b
    obtain ⟨rfl,y,k⟩ := Series.more.mp v
    apply ih _ k
    obtain ⟨c,d,a⟩ := b
    rcases edge y with r|r|⟨_,z,w⟩
    · exact ⟨c.next r,fun u => d (CanLam.back r u),a.trans (betaX r)⟩
    · exact ⟨.back r c,fun u => d (CanLam.forward r u),a.trans (betaX r).symm⟩
    · exact ⟨cleanStep z w c,fun u => d (w.symm.can u),a.trans (cleanAnswer z w c)⟩

end TLCA18.Hits
