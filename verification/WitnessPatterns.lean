import WitnessReports

/-! Three searches, decidable with one jump over the fixed oracle H.
A failed search excludes the corresponding finite reports in the limit. -/
namespace TLCA18.Witness
open Index Oracle Divergent

abbrev StartData := Box × Word
abbrev CycleData := Box × Word × Word × Word × Nat
abbrev TestData := Box × Word × Nat

def initial (e : Ticket) (r : Nat) (c : Box) (v : StartData) :=
  Good v.1 ∧ Off r c v.1 ∧ Seed e v.1.1 (put (points v.1.2) r zero) r v.2

def Middle (a b d : Word) := ∀ j ∈ a, j ∈ d → j ∈ b

def hit (e : Ticket) (r : Nat) (c : Box) (l : Word) (z : Nat) :=
  Says c.1 (put (points c.2) r (points l)) (yes e) z

def cycle (e : Ticket) (r : Nat) (c : Box) (v : CycleData) :=
  let b := v.1
  let x := v.2.1
  let y := v.2.2.1
  let t := v.2.2.2.1
  let z := v.2.2.2.2
  Good b ∧ Off r c b ∧ Small b.1 x ∧ Small b.1 y ∧ Small b.1 t ∧ Middle x y t ∧
    hit e r b x z ∧ Negative e b.1 (put (points b.2) r (points y)) z ∧ hit e r b t z

def Fresh (n : Nat) (l : Word) := ∀ j ∈ l, n ≤ j

def trial (e : Ticket) (r : Nat) (w : Word) (c : Box) (v : TestData) :=
  Good v.1 ∧ Off r c v.1 ∧ Small v.1.1 v.2.1 ∧ Fresh c.1 v.2.1 ∧ v.2.1 ≠ [] ∧
    Gain w v.2.2 ∧ hit e r v.1 v.2.1 v.2.2

def cols (a : Word) (r : Nat) := (a.filter fun z => decide (L z = r)).map R

variable {e : Ticket} {S T : Pred} {r i j z m n : Nat} {a b l w : Word} {c d : Box}

theorem mem_cols : j ∈ cols a r ↔ pair r j ∈ a := by
  simp only [cols,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨x,⟨h,g⟩,f⟩
    rwa [← f,← g,Index.join]
  · exact fun h => ⟨_,⟨h,by simp⟩,by simp⟩

@[simp] theorem points_cols (a r) : points (cols a r) = row (points a) r :=
  funext fun _ => propext mem_cols

theorem Good.small (h : Good c) (r) : Small c.1 (cols c.2 r) :=
  fun _ g => (h.cell (i := r) (mem_cols.mp g)).2

theorem Small.lift (h : Small m a) (b : m ≤ n) : Small n a :=
  fun _ g => Nat.lt_of_lt_of_le (h _ g) b

theorem small_code (a : Word) : Small (code a) a := by
  induction a with
  | nil => simp [Small]
  | cons x l ih =>
    intro j h
    simp only [consCode,codeNat]
    rcases List.mem_cons.mp h with rfl|g
    · exact Nat.lt_succ_of_le (components _ _).1
    · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.le_of_lt (ih j g)) (components _ _).2)

theorem reflectOff (h : Away r c.1 (points c.2) T) (k : Nat) :
    ∃ d : Box, Good d ∧ Off r c d ∧ k ≤ d.1 ∧ Near k T (points d.2) := by
  obtain ⟨d,g,b,t⟩ := finiteSquare T (max c.1 k)
  exact ⟨d,g,⟨by omega,h.trans ((t.symm.cut (Nat.le_max_left _ _)).away _)⟩,
    by omega,t.symm.cut (Nat.le_max_right _ _)⟩

theorem erase_empty (h : ¬ dom T r) : put T r zero = T := by
  funext z
  apply propext
  by_cases a : L z = r
  · have v : ¬ T z := fun t => h ⟨R z,by simpa [← a] using t⟩
    simp [put,a,zero,v]
  · simp [put,a]

theorem needInitial (u : Correct e T) (h : Away r c.1 (points c.2) T)
    (f : ¬ dom T r) : ∃ v, initial e r c v := by
  obtain ⟨m,w,a⟩ := u.seed f
  obtain ⟨d,g,t,b,x⟩ := reflectOff h m
  have q := x.edit r zero
  rw [erase_empty f] at q
  exact ⟨(d,w),g,t,a.move q b⟩

/-- A positive report cannot be lost on enlarging its setting.
Only the actual oracle is assumed to give correct answers. -/
theorem persist (u : Correct e T) (h : Away r c.1 (points c.2) T)
    (none : ¬ ∃ v, cycle e r c v) (sub : ∀ j ∈ l, T (pair r j))
    (a : Says m (put T r (points l)) (yes e) z) : value e z := by
  apply Classical.byContradiction
  intro noBit
  obtain ⟨n,b⟩ := says_of ((u.neg z).mp noBit)
  obtain ⟨d,g,t,v,x⟩ := reflectOff h (max (r+1) (max (code l) (max m n)))
  have sm := small_code l
  have inc : Middle l (cols d.2 r) l := by
    intro j y _
    apply mem_cols.mpr
    exact (x.bit r (by omega) j (by have := sm j y; omega)).mp (sub j y)
  have k : Small d.1 l := sm.lift (by omega)
  have p : hit e r d l z := a.move ((x.cut (by omega : m ≤ _)).edit _ _) (by omega)
  refine none ⟨(d,l,cols d.2 r,l,z),g,t,k,g.small r,k,inc,p,.inl ?_,p⟩
  simp only [points_cols,put_row]
  exact b.move (x.cut (by omega)) (by omega)

/-- Two separate blocks with a common gain would give a return through
the empty setting. -/
theorem separate (h : Away r c.1 (points c.2) T) (none : ¬ ∃ v, cycle e r c v)
    (a₀ : Seed e c.1 (put T r zero) r w) (y : Gain w z)
    (dis : ∀ j ∈ a, j ∈ b → False)
    (p : Says m (put T r (points a)) (yes e) z)
    (q : Says n (put T r (points b)) (yes e) z) : False := by
  obtain ⟨d,g,t,v,x⟩ := reflectOff h (max c.1 (max (code a) (max (code b) (max m n))))
  refine none ⟨(d,a,[],b,z),g,t,(small_code a).lift (by omega : code a ≤ d.1),by simp [Small],
    (small_code b).lift (by omega : code b ≤ d.1),fun j u l => (dis j u l).elim,
    p.move ((x.cut (by omega : m ≤ _)).edit _ _) (by omega : m ≤ d.1),?_,
    q.move ((x.cut (by omega : n ≤ _)).edit _ _) (by omega : n ≤ d.1)⟩
  simp only [points_nil]
  exact (a₀.zero y).move ((x.cut (by omega : c.1 ≤ _)).edit _ _) (by omega)

/-- A final row consisting of fresh cells must admit a trial. Its
final contents need not be the singleton initially installed. -/
theorem needTrial (u : Correct e T) (h : Away r c.1 (points c.2) T)
    (none : ¬ ∃ v, cycle e r c v) (a₀ : Seed e c.1 (put T r zero) r w)
    (k : Away r d.1 (points d.2) T) (p : dom T r)
    (b : ∀ j, T (pair r j) → d.1 ≤ j) :
    ∃ v, trial e r w d v := by
  have keep (z) (s : Says c.1 (put T r zero) (yes e) z) : value e z :=
    persist (l := []) u h none (by simp) (by simpa using s)
  obtain ⟨z,y,t⟩ := u.gain p a₀ keep
  obtain ⟨m,g⟩ := says_of ((u.pos z).mp t)
  obtain ⟨f,gd,x,v,n⟩ := reflectOff k (max (r+1) (max d.1 m))
  have fr : Fresh d.1 (cols f.2 r) := by
    intro j l
    apply Nat.le_of_not_gt
    intro lt
    exact Nat.not_le_of_lt lt (b j ((n.bit r (by omega) j (by omega)).mpr (mem_cols.mp l)))
  have ne : cols f.2 r ≠ [] := by
    obtain ⟨j,s⟩ := (n.has r (by omega)).mp p
    have a := mem_cols.mpr (show pair r j ∈ f.2 from s)
    exact fun e => by simp [e] at a
  refine ⟨(f,cols f.2 r,z),gd,x,gd.small r,fr,ne,y,?_⟩
  simp only [hit,points_cols,put_row]
  exact g.move (n.cut (by omega)) (by omega)

end TLCA18.Witness
