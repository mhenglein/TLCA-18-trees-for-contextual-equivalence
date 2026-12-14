import WitnessDegree

/-! Even finitely many exceptional rows cannot suffice. Their
domain answers could be built into a finite program. -/
namespace TLCA18.Witness
open Index Oracle Divergent

variable {F G V B : Pred}

def InfiniteRows (V : Pred) :=
  ∀ n, ∃ i, n ≤ i ∧ ∀ k, ∃ j, k ≤ j ∧ V (pair i j)

def patch (n : Nat) (F V : Pred) : Pred := fun z =>
  if L z < n then R z = 0 ∧ F (L z) else V z

theorem patchCost (n) (F : Pred) (u : CE B V) : CE B (patch n F V) := by
  have bit (z : Nat) (d : L z < n) : lookup (prefixOf F n) (L z) = 1 ↔ F (L z) := by
    rw [lookup_prefix d,codeBit,Degree.bit_true]
  have old := ltCheck (P.self (α := Nat)).leftN (P.const n)
  have pos := (isEq (P.self (α := Nat)).rightN (P.const 0)).and
    (isEq (lookupP (P.const (prefixOf F n)) P.self.leftN) (P.const 1))
  apply ce_iff.mpr
  apply (((old.and pos).semi).or (old.neg.semi.and (ce_iff.mp u))).congr
  intro z
  by_cases d : L z < n
  · simp [patch,d,bit z d]
  · simp [patch,d]

theorem patchDiff (n) (F : Pred) (d : Difference B V) : Difference B (patch n F V) := by
  obtain ⟨A,D,a,b,g⟩ := d
  refine ⟨_,_,patchCost n F a,patchCost n zero b,fun z => ?_⟩
  by_cases e : L z < n <;> simp [patch,e,zero,g]

theorem patchLe (n) (F : Pred) (d : Reduces V B) : Reduces (patch n F V) B := by
  have bit (z : Nat) (v : L z < n) : lookup (prefixOf F n) (L z) = 1 ↔ F (L z) := by
    rw [lookup_prefix v,codeBit,Degree.bit_true]
  have old := ltCheck (P.self (α := Nat)).leftN (P.const n)
  have pos := (isEq (P.self (α := Nat)).rightN (P.const 0)).and
    (isEq (lookupP (P.const (prefixOf F n)) P.self.leftN) (P.const 1))
  refine ⟨patchCost n F d.1,ce_iff.mpr ?_⟩
  apply (((old.and pos.neg).semi).or (old.neg.semi.and (ce_iff.mp d.2))).congr
  intro z
  by_cases y : L z < n
  · simp [patch,y,bit z y,neg]
  · simp [patch,y,neg]

theorem infinite (a : Reduces exampleSet G) (b : Reduces G exampleSet)
    (d : Difference second V) (g : Reduces V G)
    (p : ∀ i, G i ↔ ∃ j, V (pair i j)) : InfiniteRows V := by
  intro n
  apply Classical.byContradiction
  intro miss
  apply noEquivalent a b (patchDiff n G d) (patchLe n G g)
  · intro i
    by_cases y : i < n
    · simp [patch,y]
    · simpa [patch,y] using p i
  intro i
  by_cases y : i < n
  · exact ⟨1,fun j h => by simp [patch,y] at h; omega⟩
  apply Classical.byContradiction
  intro no
  apply miss
  refine ⟨i,Nat.le_of_not_gt y,fun k => ?_⟩
  apply Classical.byContradiction
  intro z
  refine no ⟨k,fun j h => Nat.lt_of_not_ge fun v => z ⟨j,v,?_⟩⟩
  simpa [patch,y] using h

theorem noSingle (a : Reduces exampleSet G) (b : Reduces G exampleSet) :
    ¬ UniqueRows.Single second G := by
  rintro ⟨V,d,g,_,p,s⟩
  exact noEquivalent a b d g p (uniqueFinite s)

/-- No total bound on positions, even without a computability condition. -/
theorem beyond (a : Reduces exampleSet G) (b : Reduces G exampleSet)
    (d : Difference second V) (g : Reduces V G)
    (p : ∀ i, G i ↔ ∃ j, V (pair i j)) (f : Nat → Nat) (n : Nat) :
    ∃ i j, n ≤ i ∧ f i < j ∧ V (pair i j) := by
  obtain ⟨i,x,t⟩ := infinite a b d g p n
  obtain ⟨j,y,z⟩ := t (f i + 1)
  exact ⟨i,j,x,y,z⟩

/-- The least hit gives an F-decidable subgraph. With a decision for
the domain G as well, the search for this hit can be totalized. -/
theorem firstHit (a : Reduces V F) (p : ∀ i, G i ↔ ∃ j, V (pair i j)) :
    ∃ W, Reduces W F ∧ (∀ i, G i ↔ ∃ j, W (pair i j)) ∧
      (∀ z, W z → V z) ∧ ∀ i j k, W (pair i j) → W (pair i k) → j = k := by
  refine ⟨_,UniqueRows.winnerLe a.flip,?_,?_,fun _ _ _ => UniqueRows.unique⟩
  · intro i
    rw [p,← UniqueRows.winnerIff]
    simp [neg]
  · intro z h
    exact Classical.byContradiction h.2

end TLCA18.Witness
