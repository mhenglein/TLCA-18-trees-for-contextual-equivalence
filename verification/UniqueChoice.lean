import UniqueRows

/-! The least survivor has a decidable tail query even when there
is no effective bound on the witness for a positive row. -/
namespace TLCA18.UniqueRows
open Index Oracle Divergent

variable {B F D : Pred}

/-- All strictly earlier candidates in this row have died. -/
def earlier (D : Pred) (z : Nat) :=
  ∀ j, j < R z → D (pair (L z) j)

def winner (D : Pred) (z : Nat) := earlier D z ∧ ¬ D z

def tail (V : Pred) (z : Nat) :=
  ∃ j, R z ≤ j ∧ V (pair (L z) j)

theorem earlierCE (a : CE B D) : CE B (earlier D) :=
  ce_iff.mpr (bounded (q := fun z j => D (pair (L z) j)) P.self.rightN
    ((ce_iff.mp a).comp (P.self.fst.leftN.pairing P.self.snd)))

theorem earlierLe (d : Reduces D F) : Reduces (earlier D) F := by
  refine ⟨earlierCE d.1,ce_iff.mpr ?_⟩
  have less : Semi F (fun z : Nat × Nat => z.2 < R z.1) := by
    apply (basic ((P.self.fst.rightN.minus P.self.snd).test (P.const 0)).neg).congr
    intro z
    simp [Nat.sub_eq_zero_iff_le]
  apply (project (q := fun z j => j < R z ∧ ¬ D (pair (L z) j))
    (less.and ((ce_iff.mp d.2).comp (P.self.fst.leftN.pairing P.self.snd)))).congr
  intro z
  simp [neg, earlier]

theorem winnerLe (d : Reduces D F) : Reduces (winner D) F := by
  have e := earlierLe d
  refine ⟨ce_iff.mpr ((ce_iff.mp e.1).and (ce_iff.mp d.2)),ce_iff.mpr ?_⟩
  apply ((ce_iff.mp e.2).or (ce_iff.mp d.1)).congr
  intro z
  simp only [neg, winner]
  grind

theorem unique {i j k : Nat} (a : winner D (pair i j)) (b : winner D (pair i k)) :
    j = k := by
  simp only [winner, earlier, left, right] at a b
  rcases Nat.lt_trichotomy j k with h|h|h
  · exact (a.2 (b.1 j h)).elim
  · exact h
  · exact (b.2 (a.1 k h)).elim

theorem winnerIff (i) :
    (∃ t, ¬ D (pair i t)) ↔ ∃ t, winner D (pair i t) := by
  simp only [winner, earlier, left, right]
  constructor
  · intro h
    obtain ⟨j,a,b⟩ := Generic.least h
    exact ⟨j,fun k u => Classical.byContradiction (b k u),a⟩
  · exact fun ⟨j,_,v⟩ => ⟨j,v⟩

theorem tailIff (z) :
    tail (winner D) z ↔ (∃ t, ¬ D (pair (L z) t)) ∧ earlier D z := by
  constructor
  · rintro ⟨j,b,h⟩
    simp only [winner, earlier, left, right] at h
    exact ⟨⟨j,h.2⟩,fun k m => h.1 k (Nat.lt_of_lt_of_le m b)⟩
  · rintro ⟨e,r⟩
    obtain ⟨j,h⟩ := (winnerIff _).mp e
    exact ⟨j,Nat.le_of_not_gt fun t => h.2 (r j t),h⟩

theorem tailLe (d : Reduces D F) (g : ∀ i, F i ↔ ∃ t, ¬ D (pair i t)) :
    Reduces (tail (winner D)) F := by
  have e := earlierLe d
  have v := Reduces.refl F
  constructor
  · apply ce_iff.mpr
    apply (((ce_iff.mp v.1).comp P.self.leftN).and (ce_iff.mp e.1)).congr
    intro z
    rw [tailIff, g]
  · apply ce_iff.mpr
    apply (((ce_iff.mp v.2).comp P.self.leftN).or (ce_iff.mp e.2)).congr
    intro z
    simp only [neg, tailIff, g]
    grind

/-- A partial single-valued graph with domain F. -/
def Single (B F : Pred) :=
  ∃ V, Difference B V ∧ Reduces V F ∧ Reduces (tail V) F ∧
    (∀ i, F i ↔ ∃ j, V (pair i j)) ∧
    ∀ i j k, V (pair i j) → V (pair i k) → j = k

theorem single (h : Rows B F) : Single B F := by
  obtain ⟨D,a,d,r⟩ := h
  exact ⟨winner D,⟨_,_,earlierCE a,a,fun _ => Iff.rfl⟩,
    winnerLe d,tailLe d r,fun i => (r i).trans (winnerIff i),
    fun _ _ _ => unique⟩

theorem projectsOfSingle (d : Reduces second F) (h : Single second F) : Projects F := by
  obtain ⟨V,⟨A,T,a,t,e⟩,v,_,g,_⟩ := h
  have f : CE second (fun _ => False) :=
    ce_iff.mpr ((basic (P.const false)).congr fun _ => by simp)
  exact ⟨(jumpStrict first).1.trans d,_,V,A,T,f,v,a,t,e,fun i => by simp [g]⟩

theorem singleIff (d : Reduces second F) : Projects F ↔ Single second F :=
  ⟨fun h => single (rows h d),projectsOfSingle d⟩

end TLCA18.UniqueRows
