import TwoLimit

/-! A final start for each ticket. As in WitnessAttempts we never
assume either enumeration event happens. Polling cannot block later visits. -/
namespace TLCA18.Two
open Index Oracle Witness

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

theorem parent_visit (a : L t = p) :
    move t = parent t p (reg t p) (now t) := by
  unfold move visit
  rw [a]
  rfl

theorem parent_at (a : acts t p) : move t = parent t p (reg t p) (now t) := by
  have h : (move t).1 = L t+1 ∨ (move t).1 = 0 := by
    rw [parent_visit (p := L t) rfl]
    unfold parent start
    repeat' first | split | simp [fire,rest]
  unfold acts at a
  exact parent_visit (by omega)

theorem fixed (h : Stable (p+1) t) (d : t ≤ u) : reg u p = reg t p :=
  unchanged d (h.clear _)

theorem must_start (p : Nat) :
    ∃ s, move s = start p (now s) ∧ Stable p (s+1) := by
  obtain ⟨t,_,h,i⟩ := reset p 0 (Nat.zero_le _)
  rcases clear_or h with k|⟨s,d,a,m⟩
  · obtain ⟨s,g,u⟩ := later p t
    have v := parent_visit u
    rw [fixed k g,i] at v
    have e : acts s p := by
      rw [acts,v]
      rfl
    exact (Nat.lt_irrefl p (k s g p e)).elim
  · have e : ph (reg s p) = 0 := by rw [unchanged d m,i]; rfl
    refine ⟨s,?_,h.later (by omega)⟩
    rw [parent_at a,parent,ite_eq_left e]

theorem done_stable (h : Stable p t) (d : ph (reg t p) = 4) : Stable (p+1) t := by
  rcases clear_or h with k|⟨s,u,a,m⟩
  · exact k
  · have v := (step_action a).progress
    rw [unchanged u m,d] at v
    have w := (step_action a).cap
    omega

theorem final_box (a : move t = fire p done c) (h : Stable p (t+1)) :
    Holds c table :=
  (pinned a (done_stable h (by rw [(fired a).2.1]; rfl))).near

theorem through (a : move t = fire p v c) (k : t+1 ≤ s) (m : Clear (p+1) (t+1) s) :
    reg s p = v ∧ Ext c (now s) := by
  refine ⟨(unchanged k m).trans (fired a).2.1,?_⟩
  rw [← (fired a).2.2.1]
  have x := (locked (Nat.le_of_eq (length_after (fired a).1)) k m).1
  exact ⟨x.1,x.2.near⟩

theorem no_wait (h : Stable (p+1) t)
    (e : ph (reg t p) = 1 ∨ ph (reg t p) = 2) :
    ¬ accept second (if ph (reg t p) = 1 then birth (task p) else death (task p))
      (cell (reg t p)) := by
  intro y
  obtain ⟨k,g⟩ := (seen_spec _ _).2 y
  obtain ⟨s,d,u⟩ := later p (max t k)
  have v := parent_visit u
  have w := g s (by omega)
  rw [fixed h (by omega : t ≤ s)] at v
  have a : acts s p := by
    rw [acts,v]
    rcases e with e|e <;> simp [parent,e] at w ⊢ <;> simp [w,fire]
  exact (Nat.lt_irrefl p (h s (by omega) p a)).elim

theorem second_wait (u : Correct (task p) table)
    (f : move t = fire p v c) (h : Stable p (t+1)) (y : ph v = 2)
    (born : accept second (birth (task p)) (cell v))
    (bad : Negative (task p) c.1 (points c.2) (cell v))
    (back : hit (task p) (atRow v) c (lastSet v) (cell v)) : False := by
  rcases clear_or h with k|⟨s,d,a,m⟩
  · have noD := no_wait k (.inr (by rw [(fired f).2.1,y]))
    simp only [(fired f).2.1,y,show ¬ (2:Nat) = 1 by decide,ite_false] at noD
    exact u.falseBit (bad.move (pinned f k).near (Nat.le_refl _)) ⟨born,noD⟩
  obtain ⟨r,g⟩ := through f d m
  have q := parent_at a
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

theorem cycle_fails (u : Correct (task p) table)
    {x : CycleData} (a : cycle (task p) r c x)
    (f : move t = fire p (waiting r x) (edit x.1 r x.2.1))
    (h : Stable p (t+1)) : False := by
  obtain ⟨_,_,_,_,_,_,firstHit,negative,lastHit⟩ := a
  rcases clear_or h with k|⟨s,d,act,m⟩
  · have noA := no_wait k (.inl (by rw [(fired f).2.1]; rfl))
    simp only [(fired f).2.1,waiting,ph,cell,ite_true] at noA
    have l := (pinned f k).near
    simp only [Holds,edit,points_setRow] at l
    exact noA (u.trueBit (Says.move firstHit l (Nat.le_refl _))).1
  obtain ⟨r₀,g⟩ := through f d m
  have q := parent_at act
  rw [r₀] at q
  have hw : ph (waiting r x) = 1 := rfl
  simp only [parent,hw,
    show ¬ (1:Nat) = 0 by decide,ite_true,ite_false] at q
  by_cases enteredA : seen s (birth (task p)) (cell (waiting r x)) = true
  · rw [ite_eq_left enteredA] at q
    apply second_wait u q (h.later (by omega)) rfl ((seen_spec _ _).1 s enteredA)
    · simp only [edit,points_setRow,nextWait,atRow,cell,waiting,data]
      exact negative.move ((off_of_edit g).2.edit _) g.1
    · simp only [Witness.hit,edit,points_setRow,nextWait,atRow,lastSet,cell,waiting,data,put_twice]
      exact Says.move lastHit ((off_of_edit g).2.edit _) g.1
  · rw [ite_eq_right enteredA] at q
    simp [acts,q,rest] at act


theorem defeats (p) (u : Correct (task p) table) (v : UniqueWitnesses (value (task p))) :
    False := by
  obtain ⟨s,f,h⟩ := must_start p
  obtain ⟨o,q,y⟩ : ∃ o, Outcome (task p) (now s) o ∧ move s = fire p o.1 o.2 :=
    ⟨_,planSpec _ _,f⟩
  rcases q with ⟨n,rfl⟩ | ⟨a,g,(⟨x,k,rfl⟩ | ⟨b,eq,d⟩)⟩
  · have act : move s = fire p done (reserve (now s)) := y
    have final := pinned act (done_stable h (by rw [(fired act).2.1]; rfl))
    have good : Good (now s) := (safe s).good
    have lt : (now s).1 < (reserve (now s)).1 := Nat.lt_succ_self _
    apply n
    apply seedExists u (fun i a _ => final i a) good.reserveBox tableWidth
    rintro ⟨j,k⟩
    have z := (good.cell ((final _ lt j).mpr k)).1
    exact Nat.lt_irrefl _ z
  · exact cycle_fails u k.1 y h
  · rw [eq] at y
    have final := pinned y (done_stable h (by rw [(fired y).2.1]; rfl))
    exact finishFails u tableWidth v g.2.le g.2.good g.1.2.2 b d final

theorem excludes {V : Pred} (d : Divergent.Difference second V) (v : Reduces V (bundle table))
    (g : CE (bundle table) (neg (dom V))) (p : CE (dom V) (neg (dom table))) :
    ¬ UniqueWitnesses V := by
  obtain ⟨e,h,rfl⟩ := ticket d v g p
  have eq : task (pair (code e) 0) = e := by simp [task]
  have k := defeats (pair (code e) 0)
  rw [eq] at k
  exact k h

end TLCA18.Two
