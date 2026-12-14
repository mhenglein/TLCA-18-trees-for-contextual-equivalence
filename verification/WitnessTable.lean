import GenericCover

/-! Finite squares remember both cell answers and nonemptiness.
A positive row may have its first point beyond the square. -/
namespace TLCA18.Witness
open Index Oracle Divergent

abbrev Word := List Nat
abbrev Box := Nat × Word

def points (a : Word) : Pred := fun z => z ∈ a

def dom (T : Pred) : Pred := fun i => ∃ j, T (pair i j)

def bundle (T : Pred) := plus first (plus (dom T) T)

def row (T : Pred) (r : Nat) : Pred := fun j => T (pair r j)

def put (T : Pred) (r : Nat) (J : Pred) : Pred :=
  fun z => if L z = r then J (R z) else T z

def setRow (a : Word) (r : Nat) (l : Word) : Word :=
  (a.filter fun z => !(decide (L z = r))) ++ l.map (pair r)

def Small (m : Nat) (a : Word) := ∀ j ∈ a, j < m

def Good (c : Box) := ∀ z ∈ c.2, L z < c.1 ∧ R z < c.1

structure Near (m : Nat) (S T : Pred) : Prop where
  bit : ∀ i, i < m → ∀ j, j < m → (S (pair i j) ↔ T (pair i j))
  has : ∀ i, i < m → (dom S i ↔ dom T i)

def Away (r m : Nat) (S T : Pred) :=
  Near m (put S r zero) (put T r zero)

def Holds (c : Box) (T : Pred) := Near c.1 (points c.2) T

def Ext (c d : Box) := c.1 ≤ d.1 ∧ Holds c (points d.2)

def Off (r : Nat) (c d : Box) := c.1 ≤ d.1 ∧ Away r c.1 (points c.2) (points d.2)

variable {S T U I J : Pred} {r i j z m n : Nat} {a b l : Word} {c d f : Box}

@[simp] theorem put_pair (S r J i j) :
    put S r J (pair i j) ↔ if i = r then J j else S (pair i j) := by simp [put]

@[simp] theorem put_here (S r J j) : put S r J (pair r j) ↔ J j := by simp

@[simp] theorem dom_put (S r J i) :
    dom (put S r J) i ↔ if i = r then ∃ j, J j else dom S i := by
  by_cases h : i = r <;> simp [dom,h]

@[simp] theorem put_twice (S r I J) : put (put S r I) r J = put S r J := by
  funext z
  by_cases e : L z = r <;> simp [put,e]

@[simp] theorem put_row (S r) : put S r (row S r) = S := by
  funext z
  by_cases e : L z = r
  · simp [put,row,← e]
  · simp [put,e]

@[simp] theorem points_setRow (a r l) :
    points (setRow a r l) = put (points a) r (points l) := by
  funext z
  apply propext
  rw [← Index.join z]
  generalize L z = i
  generalize R z = j
  have e (k) : pair r k = pair i j ↔ r = i ∧ k = j :=
    ⟨fun h => ⟨by simpa using congrArg L h,by simpa using congrArg R h⟩,
      fun ⟨u,v⟩ => by rw [u,v]⟩
  simp only [points,setRow,List.mem_append,List.mem_filter,List.mem_map,e,put_pair]
  by_cases h : i = r
  · simp [h]
  · simp [h,Ne.symm h]

@[simp] theorem points_nil : points [] = zero := by funext z; simp [points,zero]

theorem Good.cell (h : Good c) (e : points c.2 (pair i j)) : i < c.1 ∧ j < c.1 := by
  simpa using h _ e

theorem Good.edit (h : Good c) (q : r < c.1) (t : Small c.1 l) :
    Good (c.1,setRow c.2 r l) := by
  intro z e
  change points (setRow c.2 r l) z at e
  rw [points_setRow] at e
  unfold put at e
  split at e
  · exact ⟨by rwa [‹L z = r›],t _ e⟩
  · exact h _ e

theorem Near.refl (m S) : Near m S S :=
  ⟨fun _ _ _ _ => Iff.rfl,fun _ _ => Iff.rfl⟩

theorem Near.symm (h : Near m S T) : Near m T S :=
  ⟨fun i v j u => (h.bit i v j u).symm,fun i v => (h.has i v).symm⟩

theorem Near.trans (h : Near m S T) (g : Near m T U) : Near m S U :=
  ⟨fun i v j u => (h.bit i v j u).trans (g.bit i v j u),
    fun i v => (h.has i v).trans (g.has i v)⟩

theorem Near.cut (h : Near m S T) (d : n ≤ m) : Near n S T :=
  ⟨fun i v j u => h.bit i (by omega) j (by omega),fun i v => h.has i (by omega)⟩

theorem Near.edit (h : Near m S T) (r J) : Near m (put S r J) (put T r J) := by
  constructor
  · intro i v j u
    simp only [put_pair,h.bit i v j u]
  · intro i v
    simp only [dom_put,h.has i v]

theorem Near.away (h : Near m S T) (r) : Away r m S T := h.edit r zero

theorem Away.edit (h : Away r m S T) (J) : Near m (put S r J) (put T r J) := by
  simpa using Near.edit h r J

theorem Away.trans (h : Away r m S T) (g : Away r m T U) : Away r m S U :=
  Near.trans h g

theorem Away.cut (h : Away r m S T) (d : n ≤ m) : Away r n S T := Near.cut h d

theorem Ext.trans (h : Ext c d) (g : Ext d f) : Ext c f :=
  ⟨Nat.le_trans h.1 g.1,Near.trans h.2 (Near.cut g.2 h.1)⟩

theorem Ext.off (h : Ext c d) (r) : Off r c d := ⟨h.1,Near.away h.2 r⟩

theorem Off.trans (h : Off r c d) (g : Off r d f) : Off r c f :=
  ⟨Nat.le_trans h.1 g.1,h.2.trans (g.2.cut h.1)⟩

theorem Near.fresh (h : Near m S T) (g : m ≤ r) (J) : Near m S (put T r J) := by
  constructor
  · intro i v j u
    simpa [show i ≠ r by omega] using h.bit i v j u
  · intro i v
    simpa [show i ≠ r by omega] using h.has i v

theorem Near.answers (h : Near m S T) {k} (v : k ≤ m) :
    prefixOf (bundle S) k = prefixOf (bundle T) k := by
  apply List.map_congr_left
  intro z g
  have u := List.mem_range.mp g
  have y := History.snd_le z
  have x := History.snd_le (R z)
  have w := History.fst_le (R (R z))
  have t := History.snd_le (R (R z))
  have cell : S (R (R z)) ↔ T (R (R z)) := by
    simpa using h.bit (L (R (R z))) (by omega) (R (R (R z))) (by omega)
  have eq : bundle S z = bundle T z := by
    simp [bundle,plus,cell,h.has (R (R z)) (by omega)]
  rw [eq]

theorem finiteSquare (T : Pred) (k : Nat) :
    ∃ c : Box, Good c ∧ k ≤ c.1 ∧ Near k (points c.2) T := by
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
  refine ⟨(m,l),?_,km,?_,?_⟩
  · intro z h
    have e := (eq (L z) (R z)).mp (by simpa using (show points l z from h))
    exact ⟨e.1,e.2.1⟩
  · intro i hi j hj
    exact (eq i j).trans (by simp [show i < m by omega,show j < m by omega])
  · intro i hi
    refine ⟨fun ⟨j,h⟩ => ⟨j,((eq i j).mp h).2.2⟩,fun h => ?_⟩
    obtain ⟨j,hj,g⟩ := d m (Nat.le_max_right _ _) i hi h
    exact ⟨j,(eq i j).mpr ⟨by omega,hj,g⟩⟩

end TLCA18.Witness
