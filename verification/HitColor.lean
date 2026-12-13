import GenericDecision

/-! A first-jump-computable colouring obtained from the finite-extension
generic sequence.  The numerical argument only needs the stability and hit
properties below; the filtering reduction is in `HitSplit`.
-/
namespace TLCA18.Hits
open Index Oracle Divergent Generic

abbrev Word := Generic.Word

noncomputable def Color (i : Nat) : Nat := lookup (word zero (i+1)) i

theorem color_stable {s i : Nat} (h : i < (word zero s).length) :
    Color i = lookup (word zero s) i := by
  let t := max s (i+1)
  have hs : s ≤ t := Nat.le_max_left _ _
  have hi : i+1 ≤ t := Nat.le_max_right _ _
  have hi' : i < (word zero (i+1)).length := by
    exact Nat.lt_of_lt_of_le (Nat.le_refl _) (grows zero (i+1))
  have ht : lookup (word zero t) i = lookup (word zero (i+1)) i :=
    agrees zero hi hi'
  have hu : lookup (word zero t) i = lookup (word zero s) i :=
    agrees zero hs h
  unfold Color
  exact ht.symm.trans hu

theorem color_in_word {s i : Nat} (h : i < (word zero s).length) :
    Color i = lookup (word zero s) i := color_stable h

theorem color_self (i : Nat) :
    i < (word zero (i+1)).length := by
  exact Nat.lt_of_lt_of_le (Nat.le_refl _) (grows zero (i+1))

/- A finite row with a c.e. membership predicate is itself c.e. in the
empty oracle. -/
theorem hitSemi {W : Nat → Prop} (w : CE zero W) (j : Nat) :
    Semi zero (fun l : Word => ∃ i, i < l.length ∧ W i ∧ lookup l i = j) := by
  have wi : Semi zero W := ce_iff.mp w
  let lt : P (fun z : Word × Nat => decide (z.2 ∈ List.range z.1.length)) :=
    P.mem P.self.snd (P.range (lengthP P.self.fst))
  have lt' : Semi zero (fun z : Word × Nat => z.2 < z.1.length) :=
    (basic lt).congr (fun z => by simp [List.mem_range])
  have eq : P (fun z : Word × Nat => decide (lookup z.1 z.2 = j)) :=
    (lookupP P.self.fst P.self.snd).test (P.const j)
  have eq' : Semi zero (fun z : Word × Nat => lookup z.1 z.2 = j) :=
    (basic eq).congr (fun z => by simp)
  have q : Semi zero (fun z : Word × Nat =>
      z.2 < z.1.length ∧ W z.2 ∧ lookup z.1 z.2 = j) :=
    lt'.and ((wi.comp P.self.snd).and eq')
  exact project (q := fun l i => i < l.length ∧ W i ∧ lookup l i = j) q

def InfiniteAt (W : Nat → Prop) := ∀ b, ∃ i, b ≤ i ∧ W i

theorem color_hits {W : Nat → Prop} (w : CE zero W)
    (inf : InfiniteAt W) (j : Nat) : ∃ i, W i ∧ Color i = j := by
  apply Classical.byContradiction
  intro no
  have missing : ∀ s l, (∃ i, i < l.length ∧ W i ∧ lookup l i = j) →
      ¬ ∃ v, word zero s = l ++ v := by
    intro s l hp ext
    obtain ⟨i,hi,wi,ci⟩ := hp
    obtain ⟨v,hv⟩ := ext
    have hs : i < (word zero s).length := by
      rw [hv]
      simp only [List.length_append]
      omega
    have e : lookup (word zero s) i = lookup l i := by
      rw [hv]
      simp only [lookup,List.getElem?_append_left hi]
    apply no
    exact ⟨i,wi,(color_in_word hs).trans (e.trans ci)⟩
  obtain ⟨s,avoid⟩ := Generic.avoid (hitSemi w j) missing
  obtain ⟨i,bi,wi⟩ := inf ((word zero s).length)
  let v : Word := (List.replicate (i - (word zero s).length) j) ++ [j]
  have hlen : (word zero s).length ≤ i := bi
  have hi : i < (word zero s ++ v).length := by
    simp [v]
    omega
  have hitVal : lookup (word zero s ++ v) i = j := by
    unfold lookup
    rw [List.getElem?_append_right hlen]
    dsimp [v]
    rw [← List.replicate_succ']
    simp
  exact (avoid v) ⟨i,hi,wi,hitVal⟩

end TLCA18.Hits
