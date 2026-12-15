import WitnessSpectrum

/-! A background preserves entire old rows off the test row.
Only the same setting of that row is used on the two sides of a replay. -/
namespace TLCA18.Two
open Index Oracle Divergent Witness

def Few (J : Pred) :=
  ∀ a, J a → ∀ b, J b → ∀ c, J c → a ≠ b → a ≠ c → b = c

def Width (T : Pred) := ∀ i, Few (row T i)

def Keep (r : Nat) (c : Box) (T : Pred) :=
  ∀ i, i < c.1 → i ≠ r → ∀ j, points c.2 (pair i j) ↔ T (pair i j)

structure Fit (r : Nat) (c d : Box) : Prop where
  good : Good d
  width : Width (points d.2)
  le : c.1 ≤ d.1
  keep : Keep r c (points d.2)

variable {S T : Pred} {c d f : Box} {r a b : Nat} {l : Word}

theorem fewNil : Few (points []) := by simp [Few,points]
theorem fewOne (a) : Few (points [a]) := by simp [Few,points]
theorem fewTwo (a b) : Few (points [a,b]) := by
  simp only [Few,points,List.mem_cons,List.not_mem_nil,or_false]
  grind

theorem Width.edit (h : Width T) (r) (v : Few (points l)) : Width (put T r (points l)) := by
  intro i
  by_cases e : i = r
  · simpa [Few,row,e] using v
  · simpa [Few,row,e] using h i

theorem Keep.away (h : Keep r c T) : Away r c.1 (points c.2) T := by
  have bit (i) (v : i < c.1) (j) :
      put (points c.2) r zero (pair i j) ↔ put T r zero (pair i j) := by
    by_cases u : i = r
    · simp [u]
    · simp [u,h i v u j]
  exact ⟨fun i v j _ => bit i v j,fun i v => exists_congr (bit i v)⟩

theorem Fit.off (h : Fit r c d) : Off r c d := ⟨h.le,h.keep.away⟩

theorem Fit.chain (h : Fit r c d) (k : Keep r d T) : Keep r c T :=
  fun i v n j => (h.keep i v n j).trans (k i (Nat.lt_of_lt_of_le v h.le) n j)

theorem Fit.trans (h : Fit r c d) (k : Fit r d f) : Fit r c f :=
  ⟨k.good,k.width,Nat.le_trans h.le k.le,h.chain k.keep⟩

theorem Fit.edit (h : Fit r c d) (u : r < d.1) (s : Small d.1 l) (v : Few (points l)) :
    Fit r c (Witness.edit d r l) := by
  refine ⟨h.good.edit u s,?_,h.le,?_⟩
  · simpa only [Witness.edit,points_setRow] using h.width.edit r v
  · intro i x n j
    simpa [Witness.edit,n] using h.keep i x n j

/-- Strengthen Witness.finiteSquare by retaining its subset invariant. -/
theorem square (T : Pred) (k : Nat) :
    ∃ c : Box, Good c ∧ k ≤ c.1 ∧ (∀ i j, points c.2 (pair i j) → T (pair i j)) ∧
      Near k (points c.2) T := by
  have u : ∀ i, i < k → ∃ b, ∀ s, b ≤ s → dom T i → ∃ j, j < s ∧ T (pair i j) := by
    intro i _
    by_cases h : dom T i
    · obtain ⟨j,g⟩ := h
      exact ⟨j+1,fun s d _ => ⟨j,d,g⟩⟩
    · exact ⟨0,fun _ _ d => (h d).elim⟩
  obtain ⟨b,d⟩ := uniform (q := fun i s => dom T i → ∃ j, j < s ∧ T (pair i j)) k u
  let m := max k b
  classical
  let l := (List.range m).flatMap fun i =>
    ((List.range m).filter fun j => decide (T (pair i j))).map (pair i)
  have eq (i j) : points l (pair i j) ↔ i < m ∧ j < m ∧ T (pair i j) := by
    simp only [points,l,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
      decide_eq_true_eq]
    constructor
    · rintro ⟨a,ha,b',⟨hb,hb'⟩,p⟩
      have h : a = i := by simpa using congrArg L p
      have g : b' = j := by simpa using congrArg R p
      subst a b'
      exact ⟨ha,hb,hb'⟩
    · exact fun ⟨x,y,z⟩ => ⟨i,x,j,⟨y,z⟩,rfl⟩
  have km : k ≤ m := Nat.le_max_left _ _
  refine ⟨(m,l),?_,km,?_,?_,?_⟩
  · intro z h
    have e := (eq (L z) (R z)).mp (by simpa using (show points l z from h))
    exact ⟨e.1,e.2.1⟩
  · exact fun i j e => ((eq i j).mp e).2.2
  · intro i hi j hj
    exact (eq i j).trans (by simp [show i < m by omega,show j < m by omega])
  · intro i hi
    refine ⟨fun ⟨j,h⟩ => ⟨j,((eq i j).mp h).2.2⟩,fun h => ?_⟩
    obtain ⟨j,hj,g⟩ := d m (Nat.le_max_right _ _) i hi h
    exact ⟨j,(eq i j).mpr ⟨by omega,hj,g⟩⟩

theorem reflect (h : Keep r c T) (g : Good c) (u : Width T) (k : Nat) :
    ∃ d, Fit r c d ∧ k ≤ d.1 ∧ Near k T (points d.2) := by
  obtain ⟨d,b,t,a,n⟩ := square T (max c.1 k)
  refine ⟨d,⟨b,?_,by omega,?_⟩,by omega,n.symm.cut (Nat.le_max_right _ _)⟩
  · exact fun i j x m y l z => u i j (a _ _ x) m (a _ _ y) l (a _ _ z)
  · intro i x ne j
    constructor
    · intro w
      have v := (g.cell w).2
      exact (n.bit i (by omega) j (by omega)).mpr ((h i x ne j).mp w)
    · exact fun w => (h i x ne j).mpr (a _ _ w)

end TLCA18.Two
