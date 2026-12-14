import WitnessTable

/-! Oracle uses in the three searches. No correctness assumptions on
the programs are made at any of the hypothetical oracles. -/
namespace TLCA18.Witness
open Index Oracle Divergent

/-- Birth, cancellation, positive cell, negative cell, empty row,
then an enumeration of the complement of the test domain. -/
abbrev Ticket := Nat × Nat × Nat × Nat × Nat × Nat

def birth (e : Ticket) := e.1
def death (e : Ticket) := e.2.1
def yes (e : Ticket) := e.2.2.1
def no (e : Ticket) := e.2.2.2.1
def empty (e : Ticket) := e.2.2.2.2.1
def reject (e : Ticket) := e.2.2.2.2.2

def value (e : Ticket) : Pred :=
  fun z => accept second (birth e) z ∧ ¬ accept second (death e) z

def Runs (p x : Nat) (w : Word) := ∃ t, sim p (pair x (code w)) t = 2

def Says (m : Nat) (T : Pred) (p x : Nat) :=
  ∃ k, k ≤ m ∧ Runs p x (prefixOf (bundle T) k)

def Negative (e : Ticket) (m : Nat) (T : Pred) (z : Nat) :=
  Says m T (no e) z ∨ Says m T (empty e) (L z)

def Seed (e : Ticket) (m : Nat) (T : Pred) (r : Nat) (w : Word) :=
  Runs (reject e) r w ∧ ∀ i, i < w.length →
    (lookup w i = 1 ∧ ∃ j, Says m T (yes e) (pair i j)) ∨
    (lookup w i = 0 ∧ Says m T (empty e) i)

def Gain (w : Word) (z : Nat) := L z < w.length ∧ lookup w (L z) = 0

structure Correct (e : Ticket) (T : Pred) : Prop where
  pos : ∀ z, value e z ↔ accept (bundle T) (yes e) z
  neg : ∀ z, ¬ value e z ↔ accept (bundle T) (no e) z
  miss : ∀ i, ¬ dom (value e) i ↔ accept (bundle T) (empty e) i
  endAt : ∀ r, ¬ dom T r ↔ accept (dom (value e)) (reject e) r

variable {e : Ticket} {S T V : Pred} {m n p x r i j z : Nat} {w : Word}

theorem Says.move (h : Says m S p x) (a : Near m S T) (d : m ≤ n) : Says n T p x := by
  obtain ⟨k,g,t⟩ := h
  rw [a.answers g] at t
  exact ⟨k,Nat.le_trans g d,t⟩

theorem Says.lift (h : Says m S p x) (d : m ≤ n) : Says n S p x :=
  h.move (Near.refl _ _) d

theorem Says.accepted (h : Says m S p x) : accept (bundle S) p x := by
  obtain ⟨k,_,t⟩ := h
  exact ⟨k,t⟩

theorem says_of (h : accept (bundle S) p x) : ∃ m, Says m S p x := by
  obtain ⟨k,t⟩ := h
  exact ⟨k,k,Nat.le_refl _,t⟩

theorem Negative.move (h : Negative e m S z) (a : Near m S T) (d : m ≤ n) :
    Negative e n T z := h.imp (fun g => g.move a d) (fun g => g.move a d)

theorem Seed.move (h : Seed e m S r w) (a : Near m S T) (d : m ≤ n) :
    Seed e n T r w := by
  refine ⟨h.1,fun i b => ?_⟩
  rcases h.2 i b with ⟨y,j,g⟩|⟨y,g⟩
  · exact .inl ⟨y,j,g.move a d⟩
  · exact .inr ⟨y,g.move a d⟩

theorem Correct.trueBit (h : Correct e T) (a : Says m T (yes e) z) : value e z :=
  (h.pos z).mpr a.accepted

theorem Correct.falseBit (h : Correct e T) (a : Negative e m T z) : ¬ value e z := by
  rcases a with g|g
  · exact (h.neg z).mpr g.accepted
  · exact fun v => (h.miss _).mpr g.accepted ⟨R z,by simpa using v⟩

theorem Correct.seed (h : Correct e T) (d : ¬ dom T r) :
    ∃ m w, Seed e m T r w := by
  obtain ⟨k,u⟩ := (h.endAt r).mp d
  let w := prefixOf (dom (value e)) k
  let q := fun i m =>
    (lookup w i = 1 ∧ ∃ j, Says m T (yes e) (pair i j)) ∨
    (lookup w i = 0 ∧ Says m T (empty e) i)
  have a : ∀ i, i < w.length → ∃ m, ∀ n, m ≤ n → q i n := by
    intro i b
    have bit : lookup w i = code (Degree.bit (dom (value e) i)) :=
      lookup_prefix (by simpa [w] using b)
    by_cases y : dom (value e) i
    · rw [(Degree.bit_true _).mpr y] at bit
      obtain ⟨j,g⟩ := y
      obtain ⟨m,s⟩ := says_of ((h.pos _).mp g)
      exact ⟨m,fun n k => .inl ⟨bit,j,s.lift k⟩⟩
    · rw [(Degree.bit_false _).mpr y] at bit
      obtain ⟨m,s⟩ := says_of ((h.miss _).mp y)
      exact ⟨m,fun n k => .inr ⟨bit,s.lift k⟩⟩
  obtain ⟨m,g⟩ := uniform (q := q) w.length a
  exact ⟨m,w,u,g m (Nat.le_refl _)⟩

/-- If a positive row leaves every old affirmative reply true, it
must produce a gain in a previously empty row of the word. -/
theorem Correct.gain (h : Correct e T) (d : dom T r) (a : Seed e m S r w)
    (keep : ∀ z, Says m S (yes e) z → value e z) :
    ∃ z, Gain w z ∧ value e z := by
  apply Classical.byContradiction
  intro none
  have eq : w = prefixOf (dom (value e)) w.length := by
    apply correct.mp
    intro i b
    rcases a.2 i b with ⟨y,j,g⟩|⟨y,_⟩
    · exact .inl ⟨⟨j,keep _ g⟩,y⟩
    · refine .inr ⟨?_,y⟩
      rintro ⟨j,g⟩
      exact none ⟨pair i j,by simp [Gain,b,y],g⟩
  have t := a.1
  rw [eq] at t
  exact (h.endAt r).mpr ⟨w.length,t⟩ d

theorem Seed.zero (a : Seed e m S r w) (g : Gain w z) : Negative e m S z := by
  rcases a.2 _ g.1 with ⟨y,_⟩|⟨_,b⟩
  · exact (Nat.zero_ne_one (g.2.symm.trans y)).elim
  · exact .inr b

theorem ticket (d : Difference second V) (u : Reduces V (bundle T))
    (g : CE (bundle T) (neg (dom V))) (p : CE (dom V) (neg (dom T))) :
    ∃ e, Correct e T ∧ value e = V := by
  obtain ⟨A,D,a,b,h⟩ := d
  obtain ⟨aa,xa⟩ := index a
  obtain ⟨dd,xd⟩ := index b
  obtain ⟨y,hy⟩ := index u.1
  obtain ⟨n,hn⟩ := index u.2
  obtain ⟨k,hk⟩ := index g
  obtain ⟨l,hl⟩ := index p
  let e : Ticket := (aa,dd,y,n,k,l)
  have eq : value e = V := by funext z; simp only [value,birth,death,e,h,xa,xd]
  refine ⟨e,?_,eq⟩
  constructor <;> rw [eq]
  · exact hy
  · exact hn
  · exact hk
  · exact hl

end TLCA18.Witness
