import HistoryStage

/-! Finitely many injuries. If an action survives, its finite oracle
answers are permanently correct. If no action survives, a fresh input
can be tested again at every sufficiently late stage. -/
namespace TLCA18.History
open Index Oracle

variable {B : Pred} {p r s k : Nat}

def tested (B : Pred) (s : Nat) :=
  sim (R (prio s)) (pair (value s) (code
    (tape (prefixOf B (useAt s)) (past B s) (!side (prio s)) (useAt s)))) (timeAt s) = 2

theorem act_iff : acts B s ↔
    (∀ r, r < s → acts B r → prio r = prio s →
      ∃ u, (u < s ∧ acts B u) ∧ r < u ∧ prio u < prio s) ∧
    (∀ r, r < s → acts B r → prio r < prio s → r < value s) ∧ tested B s := by
  have imp (U V : Prop) : (¬ U ∨ V) ↔ (U → V) := by by_cases h : U <;> simp [h]
  rw [acts]
  simp only [ready,free,respects,tested,Bool.and_eq_true,Bool.or_eq_true,
    List.all_eq_true,List.any_eq_true,Bool.not_eq_true',Bool.eq_false_iff,
    decide_eq_true_eq,below_iff,mem,and_imp,imp, and_assoc]

def survives (B : Pred) (s : Nat) :=
  acts B s ∧ ∀ u, s < u → acts B u → prio s ≤ prio u

theorem permanent {u : Nat} (h : survives B s) (d : s < u) (a : acts B u) :
    prio s < prio u := by
  have m := h.2 u d a
  refine Nat.lt_of_le_of_ne m fun eq => ?_
  obtain ⟨v,⟨_,b⟩,w,j⟩ := (act_iff.mp a).1 s d h.1 eq
  exact Nat.not_lt_of_le (h.2 v w b) (eq.symm ▸ j)

theorem stops (B : Pred) (p : Nat) : ∃ k, ∀ s, acts B s → prio s < p → s < k := by
  induction p with
  | zero => exact ⟨0,fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ p ih =>
    obtain ⟨k,z⟩ := ih
    by_cases e : ∃ s, k ≤ s ∧ acts B s ∧ prio s = p
    · obtain ⟨s,g,a,r⟩ := e
      have h : survives B s := by
        refine ⟨a,fun u d b => ?_⟩
        apply Classical.byContradiction
        intro v
        have := z u b (by omega)
        omega
      refine ⟨s+1,fun u d b => ?_⟩
      by_cases f : s < u
      · have := permanent h f d
        omega
      · omega
    · refine ⟨k,fun u d b => ?_⟩
      by_cases m : prio u < p
      · exact z u d m
      · exact Nat.lt_of_not_ge fun w => e ⟨u,w,d,by omega⟩

/-- If a computation is never injured, lower priority witnesses
cannot touch the finite part of the other set it consulted. -/
theorem locked (h : survives B s) (i : Nat) (r : i < useAt s) :
    entered (past B s) (!side (prio s)) i = true ↔ result B (!side (prio s)) i := by
  rw [entered_iff]
  constructor
  · rintro ⟨u,⟨_,a⟩,b,c⟩; exact ⟨u,a,b,c⟩
  · rintro ⟨u,a,b,c⟩
    refine ⟨u,⟨?_,a⟩,b,c⟩
    have e : u ≠ s := by intro g; subst u; simp at b
    apply Classical.byContradiction
    intro z
    have f : s < u := by omega
    have v := (act_iff.mp a).2.1 s f h.1 (permanent h f a)
    have := use_le s
    omega

theorem tape_of {b : Bool} (h : ∀ i, i < k →
    (entered (past B s) b i = true ↔ result B b i)) :
    tape (prefixOf B k) (past B s) b k = prefixOf (plus B (result B b)) k := by
  apply List.map_congr_left
  intro j d
  have v := Nat.lt_of_le_of_lt (snd_le j) (List.mem_range.mp d)
  by_cases g : L j = 0
  · simp [plus,g,lookup_prefix v]
  · have a : entered (past B s) b (R j) = Degree.bit (result B b (R j)) :=
      Bool.eq_iff_iff.mpr ((h _ v).trans (Degree.bit_true _).symm)
    simp [plus,g,a]

theorem eventual (B : Pred) (b : Bool) (k : Nat) :
    ∃ t, ∀ s, t ≤ s →
      tape (prefixOf B k) (past B s) b k = prefixOf (plus B (result B b)) k := by
  have fix (i : Nat) : ∃ t, ∀ s, t ≤ s →
      (entered (past B s) b i = true ↔ result B b i) := by
    by_cases d : result B b i
    · obtain ⟨u,a,v,w⟩ := d
      exact ⟨u+1,fun s r => iff_of_true
        (entered_iff.mpr ⟨u,⟨r,a⟩,v,w⟩) ⟨u,a,v,w⟩⟩
    · exact ⟨0,fun s _ => iff_of_false (fun z => by
        obtain ⟨u,⟨_,a⟩,v,w⟩ := entered_iff.mp z
        exact d ⟨u,a,v,w⟩) d⟩
  obtain ⟨t,f⟩ := uniform (q := fun i s =>
    (entered (past B s) b i = true ↔ result B b i)) k (fun i _ => fix i)
  exact ⟨t,fun s r => tape_of (f s r)⟩

end TLCA18.History
