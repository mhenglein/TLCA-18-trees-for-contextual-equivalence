import GenericWords

/-! Normalize a projected difference. The time code contains a bounded
test for the positive half. Cancellation remains unbounded. -/
namespace TLCA18.UniqueRows
open Index Oracle Divergent

variable {B F G A D : Pred}

/-- The full oracle decides which candidates die. A positive row
has a surviving candidate, possibly more than one. -/
def Rows (B F : Pred) :=
  ∃ D, CE B D ∧ Reduces D F ∧ ∀ i, F i ↔ ∃ t, ¬ D (pair i t)

noncomputable def atStage (B : Pred) (f : Test Nat) (z : Nat) :=
  f (L z, prefixOf B (R z)) = true

theorem stageSemi {f : Test Nat} (h : P f) (B : Pred) :
    Semi B (atStage B f) := by
  apply finiteTest (f := fun p =>
    decide (R p.1 = p.2.length) && f (L p.1,p.2))
  · exact (P.self.fst.rightN.test (lengthP P.self.snd)).conj
      (h.comp (P.self.fst.leftN.mk P.self.snd))
  intro z
  simp [atStage, length_prefix, eq_comm (a := R z)]

theorem stageDecision {f : Test Nat} (h : P f) (B : Pred) :
    Reduces (atStage B f) B :=
  ⟨ce_iff.mpr (stageSemi h B), ce_iff.mpr ((stageSemi h.neg B).congr
    (fun z => by simp [neg, atStage]))⟩

/-- A finite birth test can be computed using the base. -/
theorem births (e : CE B A) :
    ∃ V, Reduces V B ∧ ∀ i, A i ↔ ∃ s, V (pair i s) := by
  obtain ⟨f,h,a,d⟩ := ce_iff.mp e
  refine ⟨_,stageDecision h B,fun i => ?_⟩
  simp only [atStage, left, right]
  exact ⟨fun w => by
    obtain ⟨s,k⟩ := d i w
    exact ⟨s,k s (Nat.le_refl s)⟩,fun ⟨s,k⟩ => a i s k⟩

/-- Read the proposed column and the time from the second component. -/
def column (z : Nat) := pair (L z) (L (R z))
def clock (z : Nat) := R (R z)

theorem columnP : P column := P.self.leftN.pairing P.self.rightN.leftN
theorem clockP : P clock := P.self.rightN.rightN

theorem rows (h : Projects F) (d : Reduces second F) : Rows second F := by
  obtain ⟨_,K,U,A,T,k,u,a,t,e,g⟩ := h
  obtain ⟨V,v,r⟩ := births k
  obtain ⟨W,w,s⟩ := births a
  let c := fun z => V (pair (L z) (clock z))
  let b := fun z => W (pair (column z) (clock z))
  let dead := fun z => ¬ c z ∧ (¬ b z ∨ T (column z))
  have cv : Reduces c second := v.pre (P.self.leftN.pairing clockP) (fun _ => Iff.rfl)
  have bw : Reduces b second := w.pre (columnP.pairing clockP) (fun _ => Iff.rfl)
  have death : CE second dead :=
    ce_iff.mpr ((ce_iff.mp cv.2).and
      ((ce_iff.mp bw.2).or ((ce_iff.mp t).comp columnP)))
  have live (z) : ¬ dead z ↔ c z ∨ (b z ∧ U (column z)) := by
    have birth : b z → A (column z) := fun x => (s _).mpr ⟨clock z,x⟩
    rw [e]
    unfold dead
    grind
  refine ⟨dead,death,⟨death.change d,?_⟩,fun i => ?_⟩
  · exact ce_iff.mpr (((ce_iff.mp (cv.trans d).1).or
      ((ce_iff.mp (bw.trans d).1).and ((ce_iff.mp u.1).comp columnP))).congr
        (fun z => (live z).symm))
  simp only [live, g i, c, b, column, clock, left, right]
  constructor
  · rintro (x|⟨j,y⟩)
    · obtain ⟨m,l⟩ := (r i).mp x
      exact ⟨pair 0 m,.inl (by simpa using l)⟩
    · obtain ⟨m,l⟩ := (s _).mp ((e _).mp y).1
      exact ⟨pair j m,.inr (by simpa using And.intro l y)⟩
  · rintro ⟨p,l|l⟩
    · exact .inl ((r _).mpr ⟨_,l⟩)
    · exact .inr ⟨_,l.2⟩

end TLCA18.UniqueRows
