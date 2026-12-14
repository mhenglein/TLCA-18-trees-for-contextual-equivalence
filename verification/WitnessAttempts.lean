import WitnessLimit

/-! Read the last uninjured attempt of each priority. A lower rank
can stop a growing parent, but cannot fire on behalf of a waiting
parent. -/
namespace TLCA18.Witness
open Index Oracle Divergent

variable {t u s p q k r z : Nat} {c d : Box} {v : Reg} {w : Word}

theorem final_reset (p t) (l : (run t).2.length ≤ p) :
    ∃ s, t ≤ s ∧ Stable p s ∧ (run s).2.length ≤ p := by
  obtain ⟨u,h⟩ := finite_injury p
  obtain ⟨s,⟨a,b⟩,n⟩ := Generic.least (Q := fun s => t ≤ s ∧ Stable p s)
    ⟨max t u,Nat.le_max_left _ _,h.later (Nat.le_max_right _ _)⟩
  refine ⟨s,a,b,?_⟩
  by_cases g : s = t
  · rwa [g]
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
  have early := n i (Nat.lt_succ_self _)
  rcases cases_step i with x|⟨q,v,d,x,_⟩
  · exfalso
    apply early
    refine ⟨by omega,fun j a k e => ?_⟩
    rcases Nat.eq_or_lt_of_le a with rfl|f
    · simp [acts,x,rest] at e
    · exact b j f k e
  rw [length_after (fired x).1]
  apply Nat.lt_of_not_ge
  intro m
  apply early
  refine ⟨by omega,fun j a k e => ?_⟩
  rcases Nat.eq_or_lt_of_le a with rfl|f
  · have eq : q = k := by simpa [acts,x,fire] using e
    omega
  · exact b j f k e

theorem reset (p t) (l : (run t).2.length ≤ p) :
    ∃ s, t ≤ s ∧ Stable p s ∧ reg s p = idle := by
  obtain ⟨s,a,b,g⟩ := final_reset p t l
  exact ⟨s,a,b,slot_out g⟩

theorem alternative (a : acts t p) :
    (L t = p ∧ base p = p ∧ move t = parent t p (reg t p) (now t)) ∨
    (L t = p ∧ base p ≠ p ∧ ∃ b, trial (task p) (atRow (reg t (base p)))
      (data (reg t (base p))) (now t) b ∧
      move t = fire p done (add (now t) (atRow (reg t (base p))) b)) ∨
    (base (L t) = p ∧ base p = p ∧ ph (reg t p) = 3 ∧
      (¬ ∃ b, trial (task p) (atRow (reg t p)) (data (reg t p)) (now t) b) ∧
      move t = fire p done (stop (now t) (atRow (reg t p)))) := by
  have v : move t = visit t (L t) (run t) := rfl
  unfold visit at v
  split at v
  · rename_i b
    have g : (parent t (L t) (slot (run t) (L t)) (run t).1).1 = L t+1 ∨
        (parent t (L t) (slot (run t) (L t)) (run t).1).1 = 0 := by
      unfold parent start beginAt
      dsimp only
      repeat' first | split | simp [fire,rest]
    rw [← v] at g
    have e : L t = p := by unfold acts at a; omega
    subst p
    exact .inl ⟨rfl,b.symm,v⟩
  · rename_i b
    split at v
    · split at v
      · rename_i g
        unfold child at v
        dsimp only at v
        split at v
        · rename_i x
          have e : base (L t) = p := by simpa [acts,v,fire] using a
          subst p
          refine .inr (.inr ⟨rfl,base_base _,g,?_,v⟩)
          rw [task_base]
          exact pick_zero x
        · rename_i x
          have e : L t = p := by simpa [acts,v,fire] using a
          subst p
          exact .inr (.inl ⟨rfl,Ne.symm b,_,pick_some x,v⟩)
      · simp [acts,v,rest] at a
    · simp [acts,v,rest] at a

theorem parent_at (a : acts t p) (b : base p = p) (n : ph (reg t p) ≠ 3) :
    move t = parent t p (reg t p) (now t) := by
  rcases alternative a with x|x|x
  · exact x.2.2
  · exact (x.2.1 b).elim
  · exact (n x.2.2.1).elim

theorem parent_visit (a : L t = p) (b : base p = p) :
    move t = parent t p (reg t p) (now t) := by
  unfold move visit
  rw [a,ite_eq_left b.symm]; rfl

theorem fixed (h : Stable (p+1) t) (d : t ≤ u) : reg u p = reg t p :=
  unchanged d (h.clear _)

theorem must_start (b : base p = p) :
    ∃ s, move s = start p (now s) ∧ Stable p (s+1) := by
  obtain ⟨t,_,h,i⟩ := reset p 0 (Nat.zero_le _)
  rcases clear_or h with k|⟨s,d,a,m⟩
  · obtain ⟨s,g,u⟩ := later p t
    have v := parent_visit u b
    rw [fixed k g,i] at v
    have e : acts s p := by
      rw [acts,v]
      simp only [parent,idle,ph,ite_true,start,beginAt]
      repeat' first | split | rfl
    exact (Nat.lt_irrefl p (k s g p e)).elim
  · have e : ph (reg s p) = 0 := by rw [unchanged d m,i]; rfl
    refine ⟨s,?_,h.later (by omega)⟩
    rw [parent_at a b (by omega),parent,ite_eq_left e]

theorem done_stable (h : Stable p t) (d : ph (reg t p) = 4) : Stable (p+1) t := by
  rcases clear_or h with k|⟨s,u,a,m⟩
  · exact k
  · have v := (step_action a).progress
    rw [unchanged u m,d] at v
    have w := (step_action a).cap
    omega

theorem final_box (a : move t = fire p done c) (h : Stable p (t+1)) :
    Holds c table :=
  pinned a (done_stable h (by rw [(fired a).2.1]; rfl))

theorem through (a : move t = fire p v c) (k : t+1 ≤ s) (m : Clear (p+1) (t+1) s) :
    reg s p = v ∧ Ext c (now s) := by
  refine ⟨(unchanged k m).trans (fired a).2.1,?_⟩
  rw [← (fired a).2.2.1]
  exact (locked (Nat.le_of_eq (length_after (fired a).1)) k m).1

theorem no_wait (b : base p = p) (h : Stable (p+1) t)
    (e : ph (reg t p) = 1 ∨ ph (reg t p) = 2) :
    ¬ accept second (if ph (reg t p) = 1 then birth (task p) else death (task p))
      (cell (reg t p)) := by
  intro y
  obtain ⟨k,g⟩ := (seen_spec _ _).2 y
  obtain ⟨s,d,u⟩ := later p (max t k)
  have v := parent_visit u b
  have w := g s (by omega)
  rw [fixed h (by omega : t ≤ s)] at v
  have a : acts s p := by
    rw [acts,v]
    rcases e with e|e <;> simp [parent,e] at w ⊢ <;> simp [w,fire]
  exact (Nat.lt_irrefl p (h s (by omega) p a)).elim

theorem second_wait (b : base p = p) (u : Correct (task p) table)
    (f : move t = fire p v c) (h : Stable p (t+1)) (y : ph v = 2)
    (born : accept second (birth (task p)) (cell v))
    (bad : Negative (task p) c.1 (points c.2) (cell v))
    (back : hit (task p) (atRow v) c (lastSet v) (cell v)) : False := by
  rcases clear_or h with k|⟨s,d,a,m⟩
  · have noD := no_wait b k (.inr (by rw [(fired f).2.1,y]))
    simp only [(fired f).2.1,y,show ¬ (2:Nat) = 1 by decide,ite_false] at noD
    exact u.falseBit (bad.move (pinned f k) (Nat.le_refl _)) ⟨born,noD⟩
  obtain ⟨r,g⟩ := through f d m
  have q := parent_at a b (by rw [r,y]; decide)
  rw [r] at q
  simp only [parent,y,show ¬ (2:Nat) = 0 by decide,show ¬ (2:Nat) = 1 by decide,
    ite_false,ite_true] at q
  split at q
  · rename_i enteredD
    have l := final_box q (h.later (by omega))
    have pos := Says.move back (Near.edit g.2 (atRow v) (points (lastSet v))) g.1
    simp only [Holds,edit,points_setRow] at l
    exact (u.trueBit (pos.move l (Nat.le_refl _))).2 ((seen_spec _ _).1 s enteredD)
  · simp [acts,q,rest] at a

theorem off_of_edit (g : Ext (edit c r w) d) : Off r c d := by
  refine ⟨g.1,?_⟩
  simpa only [edit,Away,points_setRow,put_twice] using Near.away g.2 r

theorem cycle_fails (b : base p = p) (u : Correct (task p) table)
    {x : CycleData} (a : cycle (task p) r c x)
    (f : move t = fire p (waiting r x) (edit x.1 r x.2.1))
    (h : Stable p (t+1)) : False := by
  obtain ⟨_,_,_,_,_,_,firstHit,negative,lastHit⟩ := a
  rcases clear_or h with k|⟨s,d,act,m⟩
  · have noA := no_wait b k (.inl (by rw [(fired f).2.1]; rfl))
    simp only [(fired f).2.1,waiting,ph,cell,ite_true] at noA
    have l := pinned f k
    simp only [Holds,edit,points_setRow] at l
    exact noA (u.trueBit (Says.move firstHit l (Nat.le_refl _))).1
  obtain ⟨r₀,g⟩ := through f d m
  have q := parent_at act b (by rw [r₀]; simp [ph,waiting])
  rw [r₀] at q
  have hw : ph (waiting r x) = 1 := rfl
  simp only [parent,hw,
    show ¬ (1:Nat) = 0 by decide,ite_true,ite_false] at q
  by_cases enteredA : seen s (birth (task p)) (cell (waiting r x)) = true
  · rw [ite_eq_left enteredA] at q
    apply second_wait b u q (h.later (by omega)) rfl ((seen_spec _ _).1 s enteredA)
    · simp only [edit,points_setRow,nextWait,atRow,cell,waiting,data]
      exact negative.move ((off_of_edit g).2.edit _) g.1
    · simp only [hit,edit,points_setRow,nextWait,atRow,lastSet,cell,waiting,data,put_twice]
      exact Says.move lastHit ((off_of_edit g).2.edit _) g.1
  · rw [ite_eq_right enteredA] at q
    simp [acts,q,rest] at act

end TLCA18.Witness
