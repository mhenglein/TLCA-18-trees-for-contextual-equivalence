import WitnessAction

/-! Global invariant and irrevocability of cancellations. -/
namespace TLCA18.Witness
open Index Oracle

variable {s : State} {v u : Reg} {p q k t i j : Nat} {c d : Box}

theorem read_zero : (read 0 : Reg) = idle :=
  recover idle

theorem slot_out (h : s.2.length ≤ p) : slot s p = idle := by
  simp [slot,lookup,List.getElem?_eq_none h,read_zero]

@[simp] theorem slot_here (s p v c) : slot (update s p v c) p = v := by
  simp [slot,update,lookup,cut]

theorem slot_prev (h : q < p) : slot (update s p v c) q = slot s q := by
  have g : q < (cut s.2 p).length := by simpa [cut]
  unfold slot update
  congr 1
  change lookup (cut s.2 p ++ _) q = _
  have a (w : Word) (n) (l : n < w.length) : lookup w n = w[n] := by simp [lookup,l]
  rw [a _ _ (by simp; omega),List.getElem_append_left g]
  simp [cut]

theorem slot_later (h : p < q) : slot (update s p v c) q = idle :=
  slot_out (by simp [update,cut]; omega)

theorem Ready.keep (a : Ready c v) (d₀ : c.1 ≤ d.1) (t : Live v →
    (dom (points c.2) (atRow v) ↔ dom (points d.2) (atRow v)) ∧
    ∀ j, j < c.1 → (points c.2 (pair (atRow v) j) ↔ points d.2 (pair (atRow v) j))) :
    Ready d v := by
  refine ⟨fun b => Nat.lt_of_lt_of_le (a.inside b) d₀,
    fun b => (a.mid b).lift d₀,fun b => (a.ends b).lift d₀,?_,?_⟩
  · intro b j g k
    exact a.safe b j g (((t (.inl b)).2 j (a.ends (.inl b) _ g)).mpr k)
  · intro b
    exact (t (.inr (.inr b))).1.mp (a.positive b)

theorem Sound.frame (a : Sound s) (b : Action s.1 (slot s p) d v) (h : q < p)
    (l : Live (slot s q)) :
    (dom (points s.1.2) (atRow (slot s q)) ↔ dom (points d.2) (atRow (slot s q))) ∧
    ∀ j, j < s.1.1 → (points s.1.2 (pair (atRow (slot s q)) j) ↔
      points d.2 (pair (atRow (slot s q)) j)) :=
  b.frame _ ((a.ready _).inside l) (a.apart _ _ h l)

theorem Sound.step (a : Sound s) (b : Action s.1 (slot s p) d v) :
    Sound (update s p v d) := by
  refine ⟨b.good,?_,?_⟩
  · intro q
    rcases Nat.lt_trichotomy q p with h|rfl|h
    · rw [slot_prev h]
      exact (a.ready q).keep b.wide (a.frame b h)
    · rw [slot_here]; exact b.ready
    · rw [slot_later h]; exact ready_idle _
  · intro i j w x y
    have h : j ≤ p := by
      apply Nat.le_of_not_gt
      intro g
      rw [slot_later g] at y
      simp [Live,idle,ph] at y
    have m := Nat.lt_of_lt_of_le w h
    rw [slot_prev m] at x ⊢
    rcases Nat.lt_or_eq_of_le h with n|rfl
    · rw [slot_prev n] at y ⊢
      exact a.apart i j w x y
    · rw [slot_here] at y ⊢
      rcases b.origin y with g|⟨l,t⟩
      · exact Nat.ne_of_lt (Nat.lt_of_lt_of_le ((a.ready i).inside x) g)
      · rw [t]
        exact a.apart _ _ w x l

def Valid (s : State) (a : Move) :=
  a = rest ∨ ∃ p v d, a = fire p v d ∧ Action s.1 (slot s p) d v

theorem valid_start (a : Sound s) (e : ph (slot s p) = 0) :
    Valid s (start p s.1) := by
  unfold start
  dsimp only
  split
  · exact .inr ⟨_,_,_,rfl,ordinary e (ext_reserve _) a.good.reserveBox
      (ready_done _) (by decide) (by decide) (by simp [Live,done,ph])⟩
  · rename_i g
    have h := pick_some g
    unfold beginAt
    dsimp only
    split
    · exact .inr ⟨_,_,_,rfl,at_start e h⟩
    · rename_i n
      exact .inr ⟨_,_,_,rfl,at_cycle e h (pick_some n)⟩

theorem valid_visit (a : Sound s) (t p) : Valid s (visit t p s) := by
  unfold visit
  split
  · unfold parent
    split
    · exact valid_start a ‹_›
    · split
      · rename_i y
        split
        · exact .inr ⟨_,_,_,rfl,at_middle a.good (a.ready p) y⟩
        · exact .inl rfl
      · split
        · rename_i y
          split
          · exact .inr ⟨_,_,_,rfl,at_last a.good (a.ready p) y⟩
          · exact .inl rfl
        · exact .inl rfl
  · split
    · rename_i i
      split
      · rename_i y
        unfold child
        dsimp only
        split
        · exact .inr ⟨_,_,_,rfl,at_stop a.good (a.ready _) y⟩
        · rename_i n
          exact .inr ⟨_,_,_,rfl,at_add i a.good (a.ready _) y (pick_some n)⟩
      · exact .inl rfl
    · exact .inl rfl

theorem sound (t) : Sound (run t) := by
  induction t with
  | zero =>
    have a (p) : slot (run 0) p = idle := slot_out (Nat.zero_le _)
    refine ⟨by simp [Good,run],fun p => ?_,?_⟩
    · rw [a]; exact ready_idle _
    · simp [a,Live,idle,ph]
  | succ t ih =>
    rw [run_step]
    have h : Valid (run t) (move t) := valid_visit ih _ _
    rcases h with e|⟨p,v,d,e,b⟩
    · rw [e,apply_rest]; exact ih
    · rw [e,apply_fire]; exact ih.step b

theorem cases_step (t) : move t = rest ∨ ∃ p v d, move t = fire p v d ∧
    Action (now t) (reg t p) d v := valid_visit (sound t) t (L t)

theorem step_action (a : acts t p) :
    Action (now t) (reg t p) (now (t+1)) (reg (t+1) p) := by
  rcases cases_step t with k|⟨q,v,d,k,b⟩
  · simp [acts,k,rest] at a
  · have e : q = p := by simpa [acts,k,fire] using a
    subst q
    unfold now reg
    rw [run_step t,k,apply_fire,slot_here]
    exact b

theorem wider (t) : (now t).1 ≤ (now (t+1)).1 := by
  rcases cases_step t with k|⟨p,_,_,v,_⟩
  · simp [now,run_step t,k]
  · exact (step_action (t := t) (p := p) (by simp [acts,v,fire])).wide

/-- A cell lost at an earlier stage is neither present nor reserved. -/
def Closed (s : State) (i j : Nat) :=
  i < s.1.1 ∧ j < s.1.1 ∧ ¬ points s.1.2 (pair i j) ∧ ∀ q, ¬ Future (slot s q) i j

theorem closed_step (a : Sound s) (b : Action s.1 (slot s p) d v)
    (h : Closed s i j ∨ points s.1.2 (pair i j)) (miss : ¬ points d.2 (pair i j)) :
    Closed (update s p v d) i j := by
  have x : i < s.1.1 ∧ j < s.1.1 :=
    h.elim (fun w => ⟨w.1,w.2.1⟩) (fun w => a.good.cell w)
  refine ⟨Nat.lt_of_lt_of_le x.1 b.wide,Nat.lt_of_lt_of_le x.2 b.wide,miss,?_⟩
  intro q f
  rcases Nat.lt_trichotomy q p with g|rfl|g
  · rw [slot_prev g] at f
    rcases h with h|h
    · exact h.2.2.2 _ f
    · rw [f.1] at miss h
      exact miss (((a.frame b g f.live).2 _ x.2).mp h)
  · rw [slot_here] at f
    obtain ⟨k,r⟩ := b.reserve i x.1 j x.2 (.inr f)
    exact h.elim (fun z => k.elim z.2.2.1 (z.2.2.2 _)) (fun w => miss (r w))
  · rw [slot_later g] at f
    have := f.live
    simp [Live,idle,ph] at this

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
      exact closed_step (sound t) vp h f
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

end TLCA18.Witness
