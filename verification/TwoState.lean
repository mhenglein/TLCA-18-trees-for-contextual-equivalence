import TwoCost

/-! One register per candidate. Only the two waits can advance an
initialized register. Extend C038's action invariant to full rows. -/
namespace TLCA18.Two
open Index Oracle Witness
noncomputable section

def start (p : Nat) (c : Box) : Move :=
  fire p (plan (task p,c)).1 (plan (task p,c)).2

def parent (t p : Nat) (v : Reg) (c : Box) : Move :=
  if ph v = 0 then start p c
  else if ph v = 1 then
    if seen t (birth (task p)) (cell v) then fire p (nextWait v) (edit c (atRow v) (data v))
    else rest
  else if ph v = 2 then
    if seen t (death (task p)) (cell v) then fire p done (edit c (atRow v) (lastSet v))
    else rest
  else rest

def visit (t p : Nat) (s : State) := parent t p (slot s p) s.1

def run : Nat → State
  | 0 => ((0,[]),[])
  | t+1 => applyMove (run t) (visit t (L t) (run t))

def now (t : Nat) := (run t).1
def reg (t p : Nat) := slot (run t) p
def move (t : Nat) := visit t (L t) (run t)
def acts (t p : Nat) := (move t).1 = p+1

theorem run_step (t) : run (t+1) = applyMove (run t) (move t) := rfl

def Bounded (v : Reg) := Few (points (data v)) ∧ Few (points (lastSet v))

structure Safe (s : State) : Prop extends Sound s where
  width : Width (points s.1.2)
  bounded : ∀ p, Bounded (slot s p)

structure Step (c : Box) (v : Reg) (d : Box) (u : Reg) : Prop extends Action c v d u where
  width : Width (points d.2)
  bounded : Bounded u
  exactRows : ∀ i, i < c.1 → (Live v → i ≠ atRow v) →
    ∀ j, points c.2 (pair i j) ↔ points d.2 (pair i j)

variable {s : State} {v u : Reg} {p q k t i j : Nat} {c d : Box}

theorem Safe.step (a : Safe s) (h : Step s.1 (slot s p) d v) :
    Safe (update s p v d) := by
  refine ⟨a.toSound.step h.toAction,h.width,fun q => ?_⟩
  rcases Nat.lt_trichotomy q p with b|rfl|b
  · rw [slot_prev b]; exact a.bounded q
  · rw [slot_here]; exact h.bounded
  · rw [slot_later b]; exact ⟨fewNil,fewNil⟩

theorem doneStep (a : ph v = 0) (h : Fit c.1 (reserve c) d) : Step c v d done := by
  have ext := off_ext (((ext_reserve c).off c.1).trans h.off) (Nat.le_refl _)
  refine ⟨ordinary a ext h.good (ready_done _) (by decide) (by decide)
    (by simp [Live,done,ph]),h.width,⟨fewNil,fewNil⟩,?_⟩
  exact fun i g _ => h.keep i (Nat.lt_succ_of_lt g) (Nat.ne_of_lt g)

theorem firstStep {e : Ticket} {o : Output} (a : ph v = 0) (g : Good c)
    (w : Width (points c.2)) (k : Outcome e c o) : Step c v o.2 o.1 := by
  rcases k with ⟨_,rfl⟩ | ⟨b,h,(⟨l,⟨u,f,x,y,z⟩,rfl⟩ | ⟨_,eq,finish⟩)⟩
  · exact doneStep a ⟨g.reserveBox,w,Nat.le_refl _,fun _ _ _ _ => Iff.rfl⟩
  · have r : c.1 < b.1.1 := h.2.le
    have d := h.2.trans (f.edit (Nat.lt_of_lt_of_le r f.le) u.2.2.1 x)
    exact ⟨at_cycle a h.1 u,d.width,⟨y,z⟩,fun i t _ =>
      d.keep i (Nat.lt_succ_of_lt t) (Nat.ne_of_lt t)⟩
  · rw [eq]
    exact doneStep a (h.2.trans (finish.fit h.2.le))

theorem switched {l : Word} (a : Action c v (edit c (atRow v) l) u)
    (w : Width (points c.2)) (t : Live v) (b : Few (points l)) (f : Bounded u) :
    Step c v (edit c (atRow v) l) u := by
  refine ⟨a,?_,f,?_⟩
  · simpa only [edit,points_setRow] using w.edit (atRow v) b
  · intro i _ n j
    simp [edit,n t]

def Valid (s : State) (a : Move) :=
  a = rest ∨ ∃ p v d, a = fire p v d ∧ Step s.1 (slot s p) d v

theorem valid_visit (a : Safe s) (t p) : Valid s (visit t p s) := by
  unfold visit parent
  split
  · exact .inr ⟨p,_,_,rfl,firstStep ‹_› a.good a.width (planSpec _ _)⟩
  · have l := a.bounded p
    split
    · rename_i y
      split
      · exact .inr ⟨p,_,_,rfl,switched (at_middle a.good (a.ready p) y) a.width
          (.inl y) l.1 ⟨fewNil,l.2⟩⟩
      · exact .inl rfl
    · split
      · rename_i y
        split
        · exact .inr ⟨p,_,_,rfl,switched (at_last a.good (a.ready p) y) a.width
            (.inr (.inl y)) l.2 ⟨fewNil,fewNil⟩⟩
        · exact .inl rfl
      · exact .inl rfl

theorem safe (t) : Safe (run t) := by
  induction t with
  | zero =>
    have a (p) : slot (run 0) p = idle := slot_out (Nat.zero_le _)
    refine ⟨⟨by simp [Good,run],fun p => ?_,?_⟩,?_,?_⟩
    · rw [a]; exact ready_idle _
    · simp [a,Live,idle,ph]
    · simp [Width,Few,row,run,zero]
    · intro p; rw [a]; exact ⟨fewNil,fewNil⟩
  | succ t ih =>
    rw [run_step]
    have h : Valid (run t) (move t) := valid_visit ih _ _
    rcases h with e|⟨p,v,d,e,b⟩
    · rw [e,apply_rest]; exact ih
    · rw [e,apply_fire]; exact ih.step b

theorem cases_step (t) : move t = rest ∨ ∃ p v d, move t = fire p v d ∧
    Step (now t) (reg t p) d v := valid_visit (safe t) t (L t)

theorem step_action (a : acts t p) :
    Action (now t) (reg t p) (now (t+1)) (reg (t+1) p) := by
  rcases cases_step t with k|⟨q,v,d,k,b⟩
  · simp [acts,k,rest] at a
  · have e : q = p := by simpa [acts,k,fire] using a
    subst q
    unfold now reg
    rw [run_step t,k,apply_fire,slot_here]
    exact b.toAction

/-- The no-return argument of Witness.lasting with the stronger local action. -/
def present (t z : Nat) := points (now t).2 z

theorem lasting {m n z} (a : present m z) (b : m ≤ n) (d : ¬ present n z)
    {k} (w : n ≤ k) : ¬ present k z := by
  rw [← Index.join z] at a d ⊢
  have forward (t) (h : Closed (run t) (L z) (R z) ∨ present t (pair (L z) (R z)))
      (f : ¬ present (t+1) (pair (L z) (R z))) :
      Closed (run (t+1)) (L z) (R z) := by
    unfold present now at f
    rw [run_step t] at f ⊢
    rcases cases_step t with g|⟨p,v,c,g,vp⟩
    · rw [g,apply_rest] at f ⊢
      exact h.resolve_right f
    · rw [g,apply_fire] at f ⊢
      exact closed_step (safe t).toSound vp.toAction h f
  have went : Closed (run n) (L z) (R z) ∨ present n (pair (L z) (R z)) := by
    clear w d
    induction b with
    | refl => exact .inr a
    | @step t _ ih =>
      by_cases e : present (t+1) (pair (L z) (R z))
      · exact .inr e
      · exact .inl (forward t ih e)
  have stay : Closed (run k) (L z) (R z) := by
    induction w with
    | refl => exact went.resolve_right d
    | @step t _ ih =>
      apply forward t (.inl ih)
      unfold present now
      rw [run_step t]
      rcases cases_step t with g|⟨p,v,c,g,vp⟩
      · rw [g,apply_rest]; exact ih.2.2.1
      · rw [g,apply_fire]
        intro e
        have u := (vp.reserve _ ih.1 _ ih.2.1 (.inl e)).1
        exact u.elim ih.2.2.1 (ih.2.2.2 _)
  exact stay.2.2.1

end

end TLCA18.Two
