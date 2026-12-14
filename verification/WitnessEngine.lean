import WitnessPatterns

/-! One register per priority. An action writes one register and
clears all lower priorities. Their points stay in the table. -/
namespace TLCA18.Witness
open Index Oracle Divergent
noncomputable section

/-- Phase, reserved row, middle setting or query word, last setting,
and the cell being tested. The phases are idle, wait for birth, wait
for death, grow, and finished. -/
abbrev Reg := Nat × Nat × Word × Word × Nat
abbrev State := Box × Word
abbrev Move := Nat × Reg × Box

def ph (v : Reg) := v.1
def atRow (v : Reg) := v.2.1
def data (v : Reg) := v.2.2.1
def lastSet (v : Reg) := v.2.2.2.1
def cell (v : Reg) := v.2.2.2.2

def idle : Reg := (0,0,[],[],0)
def done : Reg := (4,0,[],[],0)
def grow (r : Nat) (w : Word) : Reg := (3,r,w,[],0)
def waiting (r : Nat) (v : CycleData) : Reg :=
  (1,r,v.2.2.1,v.2.2.2.1,v.2.2.2.2)
def nextWait (v : Reg) : Reg := (2,atRow v,[],lastSet v,cell v)

def slot (s : State) (p : Nat) : Reg := read (lookup s.2 p)
def base (p : Nat) := pair (L p) 0
def task (p : Nat) : Ticket := read (L p)

def reserve (c : Box) : Box := (c.1 + 1,c.2)
def edit (c : Box) (r : Nat) (l : Word) : Box := (c.1,setRow c.2 r l)
def add (c : Box) (r : Nat) (v : TestData) :=
  edit v.1 r (cols c.2 r ++ v.2.1)
def stop (c : Box) (r : Nat) := edit (reserve c) r [c.1]

variable {α : Type} [Enc α] [Full α] {Q : α → Prop}

def Picked (Q : α → Prop) (n : Nat) :=
  (n = 0 ∧ ¬ ∃ x, Q x) ∨
    ∃ i, n = i+1 ∧ Q (read i) ∧ ∀ j, j < i → ¬ Q (read j)

theorem pickable (Q : α → Prop) : ∃ n, Picked Q n := by
  by_cases h : ∃ x, Q x
  · obtain ⟨x,a⟩ := h
    obtain ⟨i,b,d⟩ := Generic.least (Q := fun i => Q (read i)) ⟨code x,by simpa⟩
    exact ⟨_,.inr ⟨i,rfl,b,d⟩⟩
  · exact ⟨0,.inl ⟨rfl,h⟩⟩

def pick (Q : α → Prop) := Classical.choose (pickable Q)

theorem picked_iff (n : Nat) : Picked Q n ↔ pick Q = n := by
  have a := Classical.choose_spec (pickable Q)
  change Picked Q (pick Q) at a
  refine ⟨fun b => ?_,fun h => h ▸ a⟩
  rcases a with ⟨v,x⟩|⟨i,v,x,u⟩ <;> rcases b with ⟨w,y⟩|⟨j,w,y,t⟩
  · exact v.trans w.symm
  · exact (x ⟨_,y⟩).elim
  · exact (y ⟨_,x⟩).elim
  · have ij : i = j :=
      Nat.le_antisymm (Nat.le_of_not_gt fun d => u j d y)
        (Nat.le_of_not_gt fun d => t i d x)
    rw [v,w,ij]

def chosen (n : Nat) : α := read (n-1)

theorem pick_zero (h : pick Q = 0) : ¬ ∃ x, Q x := by
  rcases (picked_iff _).mpr h with v|⟨_,e,_⟩
  · exact v.2
  · contradiction

theorem pick_some (h : pick Q ≠ 0) : Q (chosen (pick Q)) := by
  rcases (picked_iff _).mpr (rfl : pick Q = _) with v|⟨i,e,t,_⟩
  · exact (h v.1).elim
  · simpa [chosen,e]

/-- Both waits look at all evidence so far, including cancellation
that might have preceded the birth. -/
def seen (s e z : Nat) :=
  search universalTest (pair e z) (prefixOf second s)

theorem seen_spec : ∀ e z, (∀ s, seen s e z = true → accept second e z) ∧
    (accept second e z → ∃ k, ∀ s, k ≤ s → seen s e z = true) := by
  intro e z
  have eq (x) : jump second x ↔ ∃ k t, universalTest (x,prefixOf second k,t) = true := by
    simp [jump,accept,universalTest]
  -- Use the particular search function in the proof of the certificate.
  constructor
  · intro s h
    simp only [seen,search,length_prefix,List.any_eq_true,List.mem_range,
      Nat.lt_succ_iff] at h
    obtain ⟨k,g,t,_,u⟩ := h
    rw [cut_prefix g] at u
    simpa [jump] using (eq _).mpr ⟨k,t,u⟩
  · intro t
    obtain ⟨k,u,v⟩ := (eq (pair e z)).mp (by simpa [jump])
    refine ⟨max k u,fun s b => ?_⟩
    simp only [seen,search,length_prefix,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]
    exact ⟨k,by omega,u,by omega,by rwa [cut_prefix (show k ≤ s by omega)]⟩

/-- A zero first component means no action. An action at priority p
is tagged p+1, including a callback from a child to its base. -/
def rest : Move := (0,idle,0,[])
def fire (p : Nat) (v : Reg) (c : Box) : Move := (p+1,v,c)

def beginAt (p r : Nat) (a : StartData) : Move :=
  let n := pick (cycle (task p) r a.1)
  let v : CycleData := chosen n
  if n = 0 then fire p (grow r a.2) (edit a.1 r [0])
  else fire p (waiting r v) (edit v.1 r v.2.1)

def start (p : Nat) (c : Box) : Move :=
  let n := pick (initial (task p) c.1 (reserve c))
  if n = 0 then fire p done (reserve c)
  else beginAt p c.1 (chosen n)

def parent (t p : Nat) (v : Reg) (c : Box) : Move :=
  if ph v = 0 then start p c
  else if ph v = 1 then
    if seen t (birth (task p)) (cell v) then fire p (nextWait v) (edit c (atRow v) (data v))
    else rest
  else if ph v = 2 then
    if seen t (death (task p)) (cell v) then fire p done (edit c (atRow v) (lastSet v))
    else rest
  else rest

def child (p : Nat) (v : Reg) (c : Box) : Move :=
  let n := pick (trial (task p) (atRow v) (data v) c)
  if n = 0 then fire (base p) done (stop c (atRow v))
  else fire p done (add c (atRow v) (chosen n))

def visit (t p : Nat) (s : State) : Move :=
  if p = base p then parent t p (slot s p) s.1
  else if ph (slot s p) = 0 then
    if ph (slot s (base p)) = 3 then child p (slot s (base p)) s.1
    else rest
  else rest

def update (s : State) (p : Nat) (v : Reg) (d : Box) : State :=
  (d,cut s.2 p ++ [code v])

def applyMove (s : State) (a : Move) : State :=
  if a.1 = 0 then s else update s (a.1-1) a.2.1 a.2.2

def run : Nat → State
  | 0 => ((0,[]),[])
  | t+1 => applyMove (run t) (visit t (L t) (run t))

def now (t : Nat) := (run t).1
def reg (t p : Nat) := slot (run t) p
def move (t : Nat) := visit t (L t) (run t)
def acts (t p : Nat) := (move t).1 = p+1

@[simp] theorem apply_rest (s) : applyMove s rest = s := by rfl
@[simp] theorem apply_fire (s p v c) :
    applyMove s (fire p v c) = update s p v c := by simp [applyMove,fire]

theorem run_step (t) : run (t+1) = applyMove (run t) (move t) := rfl

@[simp] theorem task_base (p) : task (base p) = task p := by simp [task,base]
@[simp] theorem base_base (p) : base (base p) = base p := by simp [base]

theorem base_le (p) : base p ≤ p := by
  have mono (a b : Nat) (h : a ≤ b) : tri a ≤ tri b := by
    induction h with
    | refl => exact Nat.le_refl _
    | step h ih => rw [tri]; omega
  conv => rhs; rw [← Index.join p]
  unfold base pair
  exact Nat.add_le_add_right (mono _ _ (by omega)) _

theorem later (p n) : ∃ t, n ≤ t ∧ L t = p :=
  ⟨pair p n,(components p n).2,left _ _⟩

end
end TLCA18.Witness
