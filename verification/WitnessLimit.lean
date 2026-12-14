import WitnessState

/-! Finite injury, stabilization of protected answers and the limit table. -/
namespace TLCA18.Witness
open Index Oracle Divergent

variable {t u s p q k i j z : Nat} {c : Box} {v : Reg}

def Clear (p t u : Nat) := ∀ s, t ≤ s → s < u → ∀ q, acts s q → p ≤ q
def Stable (p t : Nat) := ∀ s, t ≤ s → ∀ q, acts s q → p ≤ q

theorem Stable.clear (h : Stable p t) (u) : Clear p t u :=
  fun s m _ => h s m

theorem Stable.later (h : Stable p t) (d : t ≤ u) : Stable p u :=
  fun s g => h s (Nat.le_trans d g)

theorem Clear.cut (h : Clear p t u) (d : s ≤ u) : Clear p t s :=
  fun r g v => h r g (Nat.lt_of_lt_of_le v d)

theorem fired (a : move t = fire p v c) :
    acts t p ∧ reg (t+1) p = v ∧ now (t+1) = c ∧ (run (t+1)).2.length = p+1 := by
  refine ⟨by simp [acts,a,fire],?_⟩
  unfold reg now
  rw [run_step t,a,apply_fire,slot_here]
  simp [update,cut]

theorem action_at (a : acts t p) : move t = fire p (reg (t+1) p) (now (t+1)) := by
  rcases cases_step t with h|⟨q,v,c,h,_⟩
  · simp [acts,h,rest] at a
  · have e : q = p := by simpa [acts,h,fire] using a
    subst q
    rw [(fired h).2.1,(fired h).2.2.1,h]

theorem length_after (h : acts t p) : (run (t+1)).2.length = p+1 :=
  (fired (action_at h)).2.2.2

theorem unchanged (d : t ≤ u) (h : Clear (p+1) t u) : reg u p = reg t p := by
  induction d with
  | refl => rfl
  | @step n v ih =>
    rw [← ih (h.cut (Nat.le_succ _))]
    unfold reg
    rw [run_step n]
    rcases cases_step n with w|⟨q,_,_,w,_⟩
    · rw [w,apply_rest]
    · have f := h n v (Nat.lt_succ_self _) q (fired w).1
      rw [w,apply_fire,slot_prev f]

theorem first_act (h : Stable p t) (ex : ∃ s, t ≤ s ∧ acts s p) :
    ∃ s, t ≤ s ∧ acts s p ∧ Clear (p+1) t s := by
  obtain ⟨s,⟨g,a⟩,m⟩ := Generic.least ex
  refine ⟨s,g,a,fun k d x q v => ?_⟩
  have u := h k d q v
  have n : p ≠ q := by rintro rfl; exact m _ x ⟨d,v⟩
  omega

theorem clear_or (h : Stable p t) :
    Stable (p+1) t ∨ ∃ s, t ≤ s ∧ acts s p ∧ Clear (p+1) t s := by
  by_cases ex : ∃ s, t ≤ s ∧ acts s p
  · exact .inr (first_act h ex)
  · left
    intro s d q a
    have u := h s d q a
    have n : p ≠ q := by rintro rfl; exact ex ⟨s,d,a⟩
    omega

theorem settle (h : Stable p t) (b : 4 ≤ ph (reg t p) + k) :
    ∃ u, t ≤ u ∧ Stable (p+1) u := by
  induction k generalizing t with
  | zero =>
    rcases clear_or h with g|⟨s,d,a,m⟩
    · exact ⟨_,Nat.le_refl _,g⟩
    · have x := (step_action a).progress
      have y := (step_action a).cap
      rw [unchanged d m] at x
      omega
  | succ k ih =>
    rcases clear_or h with g|⟨s,d,a,m⟩
    · exact ⟨_,Nat.le_refl _,g⟩
    · have x := (step_action a).progress
      rw [unchanged d m] at x
      obtain ⟨u,z,w⟩ := ih (t := s+1) (h.later (Nat.le_succ_of_le d)) (by omega)
      exact ⟨u,by omega,w⟩

theorem finite_injury (p : Nat) : ∃ t, Stable p t := by
  induction p with
  | zero => exact ⟨0,fun _ _ _ _ => Nat.zero_le _⟩
  | succ p ih =>
    obtain ⟨t,h⟩ := ih
    obtain ⟨u,_,g⟩ := settle (k := 4) h (by omega)
    exact ⟨u,g⟩

/-- After rank p acts, any lower priority still able to change an
old row exceptionally must have obtained that row after this cutoff. -/
def Beyond (p m : Nat) (s : State) :=
  ∀ q, p < q → Live (slot s q) → m ≤ atRow (slot s q)

theorem beyond_length (l : (run t).2.length ≤ p+1) (m) : Beyond p m (run t) := by
  intro q f a
  rw [slot_out (by omega : (run t).2.length ≤ q)] at a
  simp [Live,ph,idle] at a

theorem locked (l : (run t).2.length ≤ p+1) (d : t ≤ u) (h : Clear (p+1) t u) :
    Ext (now t) (now u) ∧ Beyond p (now t).1 (run u) := by
  induction d with
  | refl => exact ⟨⟨Nat.le_refl _,Near.refl _ _⟩,beyond_length l _⟩
  | @step n f ih =>
    obtain ⟨⟨w,g⟩,k⟩ := ih (h.cut (Nat.le_succ _))
    unfold now at *
    rw [run_step n]
    rcases cases_step n with a|⟨q,v,b,a,u⟩
    · rw [a,apply_rest]
      exact ⟨⟨w,g⟩,k⟩
    rw [a,apply_fire]
    have lt : p < q := h n f (Nat.lt_succ_self _) q (fired a).1
    have r : Near (run t).1.1 (points (run n).1.2) (points b.2) := by
      have y (i) (x : i < (run t).1.1) :=
        u.frame i (Nat.lt_of_lt_of_le x w)
          (fun m => Nat.ne_of_lt (Nat.lt_of_lt_of_le x (k q lt m)))
      exact ⟨fun i z j jg => (y i z).2 j (Nat.lt_of_lt_of_le jg w),fun i z => (y i z).1⟩
    refine ⟨⟨Nat.le_trans w u.wide,Near.trans g r⟩,?_⟩
    intro j x y
    rcases Nat.lt_trichotomy j q with e|rfl|e
    · rw [slot_prev e] at y ⊢
      exact k j x y
    · rw [slot_here] at y ⊢
      rcases u.origin y with z|⟨z,t⟩
      · exact Nat.le_trans w z
      · rw [t]; exact k _ x z
    · rw [slot_later e] at y
      simp [Live,ph,idle] at y

def entered (z : Nat) := ∃ t, present t z
def lost (z : Nat) := ∃ s t, s ≤ t ∧ present s z ∧ ¬ present t z
def table (z : Nat) := entered z ∧ ¬ lost z

theorem stays (h : table z) (a : present t z) (d : t ≤ u) : present u z :=
  Classical.byContradiction fun g => h.2 ⟨t,u,d,a,g⟩

theorem if_fixed (h : ∀ u, t ≤ u → present u z) : table z := by
  refine ⟨⟨_,h t (Nat.le_refl _)⟩,?_⟩
  rintro ⟨a,b,x,g,f⟩
  exact lasting g x f (Nat.le_max_right t b) (h _ (Nat.le_max_left t b))

theorem limit (l : (run t).2.length ≤ p+1) (a : Stable (p+1) t) :
    Holds (now t) table := by
  have w (u) (d : t ≤ u) := (locked l d (a.clear u)).1.2
  have bit (i) (x : i < (now t).1) (j) (y : j < (now t).1) :
      points (now t).2 (pair i j) ↔ table (pair i j) := by
    constructor
    · exact fun h => if_fixed (t := t) (fun u d => (Near.bit (w u d) i x j y).mp h)
    · rintro h
      obtain ⟨s,e⟩ := h.1
      exact (Near.bit (w _ (Nat.le_max_left t s)) i x j y).mpr
        (stays h e (Nat.le_max_right _ _))
  refine ⟨bit,fun i x => ?_⟩
  constructor
  · rintro ⟨j,g⟩
    exact ⟨j,(bit i x j ((sound t).good.cell g).2).mp g⟩
  · rintro ⟨j,h⟩
    obtain ⟨s,e⟩ := h.1
    exact (Near.has (w _ (Nat.le_max_left t s)) i x).mpr
      ⟨j,stays h e (Nat.le_max_right _ _)⟩

theorem pinned (f : move t = fire p v c) (a : Stable (p+1) (t+1)) : Holds c table :=
  (fired f).2.2.1 ▸ limit (Nat.le_of_eq (length_after (fired f).1)) a

theorem monotone_cut (h : t ≤ u) : (now t).1 ≤ (now u).1 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (wider _)

end TLCA18.Witness
