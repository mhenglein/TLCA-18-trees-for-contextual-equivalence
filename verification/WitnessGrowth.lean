import WitnessAttempts

/-! If a base grows permanently, arbitrarily late fresh blocks
supply different surviving table entries in a fixed finite set of rows. -/
namespace TLCA18.Witness
open Index Oracle Divergent

variable {t u s p q k r z : Nat} {c d : Box} {v : Reg} {w : Word}

theorem holds_off (h : Holds (edit c r w) table) : Away r c.1 (points c.2) table := by
  simpa only [edit,Away,points_setRow,put_twice] using Near.away h r

theorem growth_never_stops (b : base p = p) (a : Correct (task p) table)
    (f : move t = fire p (grow r w) (edit c r [0]))
    (h : Stable p (t+1)) (g : Seed (task p) c.1 (put (points c.2) r zero) r w)
    (none : ¬ ∃ x, cycle (task p) r c x) :
    Stable (p+1) (t+1) := by
  rcases clear_or h with l|⟨s,d,y,m⟩
  · exact l
  obtain ⟨i,k⟩ := through f d m
  rcases alternative y with x|x|x
  · have eq := x.2.2
    rw [i] at eq
    simp [parent,grow,ph] at eq
    simp [acts,eq,rest] at y
  · exact (x.2.1 b).elim
  obtain ⟨_,_,_,fail,st⟩ := x
  rw [i] at fail st
  change move s = fire p done (stop (now s) r) at st
  have l := final_box st (h.later (by omega))
  have bg : Away r (now s).1 (points (now s).2) table :=
    (holds_off l).cut (Nat.le_succ _)
  have bg₀ := (off_of_edit k).2.trans (bg.cut k.1)
  have pos : r < (now s).1 := by
    have y := ((sound s).ready p).inside (show Live (reg s p) by rw [i]; simp [Live,grow,ph])
    change atRow (reg s p) < _ at y
    rw [i] at y
    exact y
  have d₀ : dom table r := by
    apply (Near.has l r (Nat.lt_succ_of_lt pos)).mp
    exact ⟨(now s).1,by simp only [stop,edit,points_setRow,put_here]; simp [points]⟩
  apply False.elim
  apply fail
  apply needTrial a bg₀ none (g.move bg₀ (Nat.le_refl _)) bg d₀
  intro j bit
  apply Nat.le_of_not_gt
  intro lt
  have v := (Near.bit l r (Nat.lt_succ_of_lt pos) j (Nat.lt_succ_of_lt lt)).mpr bit
  simp only [stop,edit,points_setRow,put_here] at v
  simp [points,show j ≠ (now s).1 by omega] at v

theorem child_final (b : base q = p) (lt : p < q)
    (h : Stable (p+1) t) (y : reg t p = grow r w)
    (k : t ≤ u) (l : (run u).2.length ≤ q) :
    ∃ s x, u ≤ s ∧ trial (task p) r w (now s) x ∧ Holds (add (now s) r x) table ∧
      (now (s+1)).1 = x.1.1 := by
  obtain ⟨i,f,d,g⟩ := reset q u l
  have stays (s) (a : i ≤ s) : reg s (base q) = grow r w := by
    rw [b,fixed h (by omega : t ≤ s),y]
  rcases clear_or d with no|⟨s,a,z,_⟩
  · obtain ⟨s,e,m⟩ := later q i
    have v : move s = child q (grow r w) (now s) := by
      unfold move visit
      rw [m,ite_eq_right (show q ≠ base q by omega)]
      change (if ph (reg s q) = 0 then if ph (reg s (base q)) = 3 then
        child q (reg s (base q)) (now s) else rest else rest) = _
      rw [fixed no e,g,stays s e]
      rfl
    unfold child at v
    dsimp only at v
    split at v
    · exact (Nat.lt_irrefl p (b ▸ h s (by omega) (base q) (fired v).1)).elim
    · exact (Nat.lt_irrefl q (no s e q (fired v).1)).elim
  · rcases alternative z with x|x|x
    · have := x.2.1; omega
    · obtain ⟨_,_,x,yes,m⟩ := x
      rw [stays s a] at yes m
      have eq : task q = task p := by rw [← b,task_base]
      rw [eq] at yes
      exact ⟨s,x,by omega,yes,final_box m (d.later (by omega)),by rw [(fired m).2.2.1]; rfl⟩
    · have := x.2.1; omega

theorem late (b : base p = p) (h : Stable (p+1) t) (y : reg t p = grow r w)
    (u : Nat) :
    ∃ s x, u ≤ s ∧ trial (task p) r w (now s) x ∧ Holds (add (now s) r x) table ∧
      (now (s+1)).1 = x.1.1 := by
  let i := max t u
  let k := (run i).2.length + p + 1
  have b₀ : base (pair (L p) k) = p := by simpa [base] using b
  have f := (components (L p) k).2
  have lt : p < pair (L p) k := by unfold k at *; omega
  have l : (run i).2.length ≤ pair (L p) k := by unfold k at *; omega
  obtain ⟨s,x,d,r⟩ := child_final b₀ lt h y (Nat.le_max_left t u) l
  exact ⟨s,x,Nat.le_trans (Nat.le_max_right _ _) d,r⟩

theorem cut_unbounded (b : base p = p) (h : Stable (p+1) t) (y : reg t p = grow r w)
    (k : Nat) : ∃ u, k ≤ (now u).1 := by
  induction k with
  | zero => exact ⟨0,Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨u,v⟩ := ih
    obtain ⟨s,x,d,a,_,eq⟩ := late b h y u
    -- Each successful installation has a nonempty block above the
    -- current cutoff. Use the registers themselves to see that the
    -- cutoff of an actual later state is that of the selected box.
    have a₀ := monotone_cut d
    obtain ⟨_,_,sm,fr,ne,_⟩ := a
    obtain ⟨j,w⟩ := List.exists_mem_of_ne_nil _ ne
    have c := fr j w
    have z := sm j w
    exact ⟨s+1,by omega⟩


def Mark (e : Ticket) (r k z : Nat) :=
  ∃ l m, Fresh k l ∧ Says m (put table r (points l)) (yes e) z

/-- Finiteness here requires no common bound or effective dependence
of the bound on the row. -/
def FiniteRows (V : Pred) := ∀ i, ∃ n, ∀ j, V (pair i j) → j < n

theorem growth_infinite (b : base p = p) (u : Correct (task p) table)
    (f : move t = fire p (grow r w) (edit c r [0]))
    (h : Stable p (t+1)) (g : Seed (task p) c.1 (put (points c.2) r zero) r w)
    (none : ¬ ∃ x, cycle (task p) r c x) :
    ¬ FiniteRows (value (task p)) := by
  intro fin
  have s₀ := growth_never_stops b u f h g none
  have a := (fired f).2.1
  have bg := holds_off (pinned f s₀)
  have a₀ := g.move bg (Nat.le_refl _)
  have misses (z) :
      ∃ k, ∀ n, k ≤ n → value (task p) z → Gain w z → ¬ Mark (task p) r n z := by
    by_cases d : ∃ k, Mark (task p) r k z
    · obtain ⟨_,l,_,_,x⟩ := d
      refine ⟨code l,fun n y _ gain => ?_⟩
      rintro ⟨v,m,q,t⟩
      exact separate bg none a₀ gain (fun j i h =>
        Nat.not_le_of_lt (small_code _ j i) (Nat.le_trans y (q _ h))) x t
    · exact ⟨0,fun n _ _ _ y => d ⟨n,y⟩⟩
  have avoid (i) : ∃ k, ∀ n, k ≤ n → ∀ j,
      value (task p) (pair i j) → Gain w (pair i j) → ¬ Mark (task p) r n (pair i j) := by
    obtain ⟨l,d⟩ := fin i
    obtain ⟨k,t⟩ := uniform (q := fun j n => value (task p) (pair i j) →
      Gain w (pair i j) → ¬ Mark (task p) r n (pair i j)) l (fun j _ => misses _)
    exact ⟨k,fun n f j v => t n f j (d j v) v⟩
  obtain ⟨k,avoids⟩ := uniform (q := fun i n => ∀ j, value (task p) (pair i j) →
    Gain w (pair i j) → ¬ Mark (task p) r n (pair i j)) w.length (fun i _ => avoid i)
  obtain ⟨m,z⟩ := cut_unbounded b s₀ a k
  obtain ⟨s,x,d,v,j,_⟩ := late b s₀ a (max m (t+1))
  obtain ⟨_,o,sm,fr,_,gain,pos⟩ := v
  have off : Away r x.1.1 (points x.1.2) table := holds_off j
  have msg := Says.move pos (off.edit _) (Nat.le_refl _)
  have l : r < x.1.1 := by
    have r₀ : atRow (reg (t+1) p) < (now (t+1)).1 :=
      ((sound (t+1)).ready p).inside (show Live (reg (t+1) p) by rw [a]; simp [Live,grow,ph])
    rw [a] at r₀
    exact Nat.lt_of_lt_of_le r₀ (Nat.le_trans (monotone_cut (by omega : t+1 ≤ s)) o.1)
  have sub (i) (q : i ∈ x.2.1) : table (pair r i) := by
    apply (Near.bit j r l i (sm _ q)).mp
    simp only [add,edit,points_setRow,put_here]
    exact List.mem_append.mpr (.inr q)
  have out := persist u bg none sub msg
  have test := avoids (now s).1 (Nat.le_trans z (monotone_cut (by omega : m ≤ s))) (L x.2.2) gain.1 (R x.2.2)
  rw [Index.join] at test
  exact test out gain ⟨_,_,fr,msg⟩

theorem diagonal (p : Nat) (b : base p = p) (u : Correct (task p) table) :
    ¬ FiniteRows (value (task p)) := by
  obtain ⟨t,a,h⟩ := must_start b
  unfold start at a
  dsimp only at a
  split at a
  · rename_i x
    have v := final_box a h
    have y : ¬ dom table (now t).1 := by
      intro g
      obtain ⟨j,d⟩ := (Near.has v (now t).1 (Nat.lt_succ_self _)).mpr g
      exact Nat.lt_irrefl _ (((sound t).good.cell d).1)
    exact (pick_zero x (needInitial u (Near.away v _) y)).elim
  · rename_i g
    have d := pick_some g
    unfold beginAt at a
    dsimp only at a
    split at a
    · rename_i x
      exact growth_infinite b u a h d.2.2 (pick_zero x)
    · rename_i x
      exact (cycle_fails b u (pick_some x) a h).elim

theorem noFinite {V : Pred} (d : Difference second V) (u : Reduces V (bundle table))
    (g : CE (bundle table) (neg (dom V))) (p : CE (dom V) (neg (dom table))) :
    ¬ FiniteRows V := by
  obtain ⟨e,a,rfl⟩ := ticket d u g p
  let q := pair (code e) 0
  have k : task q = e := by simp [q,task]
  simpa only [k] using diagonal q (by simp [base,q]) (by rwa [k])

end TLCA18.Witness
