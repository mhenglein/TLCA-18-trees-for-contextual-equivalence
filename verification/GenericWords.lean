import DivergentProjection

/-! A finite extension construction on words of natural numbers. A bit
is set just when the corresponding entry is 1. -/
namespace TLCA18.Generic
open Index Oracle Divergent

abbrev Word := List Nat

def Hits (B : Pred) (e : Nat) (w : Word) := accept B e (code w)

def Try (B : Pred) (e : Nat) (w : Word) (i : Nat) :=
  Hits B e (w ++ (read i : Word))

def Selected (B : Pred) (e : Nat) (w : Word) (i : Nat) :=
  (¬ (∃ j, Try B e w j)) ∧ i = 0 ∨
  Try B e w i ∧ ∀ j, j < i → ¬ Try B e w j

variable {B : Pred} {e i j : Nat} {w : Word}

theorem least {Q : Nat → Prop} (d : ∃ i, Q i) :
    ∃ i, Q i ∧ ∀ j, j < i → ¬ Q j := by
  obtain ⟨n,h⟩ := d
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases a : ∃ j, j < n ∧ Q j
    · obtain ⟨j,k,t⟩ := a
      exact ih j k t
    · exact ⟨n,h,fun j k t => a ⟨j,k,t⟩⟩

theorem selectExists (B e w) : ∃ i, Selected B e w i := by
  by_cases h : ∃ i, Try B e w i
  · obtain ⟨i,d⟩ := least h
    exact ⟨i,.inr d⟩
  · exact ⟨0,.inl ⟨h,rfl⟩⟩

noncomputable def select (B e w) := Classical.choose (selectExists B e w)

theorem selected (B e w) : Selected B e w (select B e w) :=
  Classical.choose_spec (selectExists B e w)

theorem unique (a : Selected B e w i) (b : Selected B e w j) : i = j := by
  rcases a with ⟨x,rfl⟩|⟨x,r⟩ <;> rcases b with ⟨y,rfl⟩|⟨y,t⟩
  · rfl
  · exact (x ⟨_,y⟩).elim
  · exact (y ⟨_,x⟩).elim
  · exact Nat.le_antisymm (Nat.le_of_not_gt (fun h => r j h y))
      (Nat.le_of_not_gt (fun h => t i h x))

noncomputable def meet (B : Pred) (e : Nat) (w : Word) :=
  w ++ (read (select B e w) : Word)

/-- The last entry diagonalizes against the eth B-enumeration. -/
noncomputable def finish (B : Pred) (e : Nat) (w : Word) :=
  w ++ [code (Degree.bit (¬ accept B e w.length))]

noncomputable def word (B : Pred) : Nat → Word
  | 0 => []
  | e+1 => finish B e (meet B e (word B e))

def branch (B : Pred) (i : Nat) := ∃ s, i < (word B s).length ∧ lookup (word B s) i = 1

theorem grows (B : Pred) (s : Nat) : s ≤ (word B s).length := by
  induction s with
  | zero => exact Nat.zero_le _
  | succ s ih =>
    rw [word,finish,meet]
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega

theorem extendsWord (B : Pred) {s t : Nat} (d : s ≤ t) : ∃ u, word B t = word B s ++ u := by
  induction d with
  | refl => exact ⟨[],by simp⟩
  | @step t _ ih =>
    obtain ⟨u,h⟩ := ih
    rw [word,finish,meet,h]
    simp only [List.append_assoc]
    exact ⟨_,rfl⟩

theorem agrees (B : Pred) {s t : Nat} (d : s ≤ t) (h : i < (word B s).length) :
    lookup (word B t) i = lookup (word B s) i := by
  obtain ⟨u,e⟩ := extendsWord B d
  simp only [e,lookup,List.getElem?_append_left h]

theorem fixed (B : Pred) {s i : Nat} (d : i < (word B s).length) :
    branch B i ↔ lookup (word B s) i = 1 := by
  refine ⟨?_,fun h => ⟨s,d,h⟩⟩
  rintro ⟨t,g,y⟩
  rcases Nat.le_total s t with a|a
  · rwa [← agrees B a d]
  · rwa [agrees B a g]

theorem escapes (B : Pred) : ¬ CE B (branch B) := by
  intro h
  obtain ⟨s,d⟩ := index h
  let w := meet B s (word B s)
  have g : w.length < (word B (s+1)).length := by simp [word,finish,w]
  have r := fixed B g
  rw [word,show finish B s _ = finish B s w from rfl,finish] at r
  simp only [lookup,List.getElem?_append_right (Nat.le_refl w.length),Nat.sub_self,
    List.getElem?_cons_zero,Option.getD_some,codeBit,Degree.bit_true,← d] at r
  exact (fun k => (r.mp k) k) (r.mpr (fun k => r.mp k k))

/-- Use only the avoidance implication of relative genericity. A family of
words with no occurrence at any prefix also misses a whole cone. -/
theorem avoid {P : Word → Prop} (c : Semi B P)
    (missing : ∀ s u, P u → ¬ ∃ v, word B s = u ++ v) :
    ∃ s, ∀ v, ¬ P (word B s ++ v) := by
  obtain ⟨e,h⟩ := index (ce_iff.mpr (c.comp Index.P.self.decode))
  have eq (w : Word) : P w ↔ Hits B e w := by simpa [Hits] using h (code w)
  refine ⟨e,fun v r => ?_⟩
  have t : Try B e (word B e) (code v) := by simpa [Try,← eq] using r
  have a : P (meet B e (word B e)) := by
    rcases selected B e (word B e) with ⟨n,_⟩|⟨k,_⟩
    · exact (n ⟨_,t⟩).elim
    · exact (eq _).mpr k
  exact missing (e+1) _ a ⟨_,rfl⟩

end TLCA18.Generic
