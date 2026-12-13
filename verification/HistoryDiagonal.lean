import HistoryLimit

/-! A surviving test puts its input inside a set whose complement
the test purported to enumerate. If no test survives, a fresh input
eventually forces one to survive. -/
namespace TLCA18.History
open Index Oracle

theorem schedule (p n k t v : Nat) : ∃ s, v ≤ s ∧ prio s = p ∧
    number s = n ∧ useAt s = k ∧ timeAt s = t := by
  refine ⟨pair p (pair n (pair k (pair t v))),?_,by simp [prio,number,useAt,timeAt]⟩
  exact Nat.le_trans (components t v).2 (Nat.le_trans (components k _).2
    (Nat.le_trans (components n _).2 (components p _).2))

theorem diagonal (B : Pred) (p : Nat) :
    ¬ ∀ x, ¬ result B (side p) x ↔
      accept (plus B (result B (!side p))) (R p) x := by
  intro exactness
  have killed (s : Nat) (a : acts B s) (d : prio s = p) :
      ∃ u, s < u ∧ acts B u ∧ prio u < p := by
    apply Classical.byContradiction
    intro r
    have live : survives B s := ⟨a,fun u w b =>
      Nat.le_of_not_gt fun v => r ⟨u,w,b,by rwa [← d]⟩⟩
    have f := (act_iff.mp a).2.2
    unfold tested at f
    rw [tape_of (locked live),d] at f
    exact (exactness _).mpr ⟨useAt s,timeAt s,f⟩ ⟨s,a,congrArg side d,rfl⟩
  obtain ⟨n,early⟩ := stops B p
  have old (s : Nat) (a : acts B s) (d : prio s = p) : s < n := by
    obtain ⟨u,v,b,k⟩ := killed s a d
    exact Nat.lt_trans v (early u b k)
  have fresh : ¬ result B (side p) (pair p n) := by
    rintro ⟨s,a,_,w⟩
    have e : prio s = p := by simpa only [value,left] using congrArg L w
    have d : number s = n := by simpa only [value,right] using congrArg R w
    have v : number s ≤ s := Nat.le_trans (fst_le _) (snd_le _)
    have := old s a e
    omega
  obtain ⟨k,t,run⟩ := (exactness _).mp fresh
  obtain ⟨j,stable⟩ := eventual B (!side p) k
  obtain ⟨s,v,a,b,c,d⟩ := schedule p n k t (max n j)
  have e : value s = pair p n := by rw [value,a,b]
  have act : acts B s := by
    apply act_iff.mpr
    rw [a,e]
    refine ⟨?_,?_,?_⟩
    · intro r _ g z
      obtain ⟨u,w,m,o⟩ := killed r g z
      exact ⟨u,⟨Nat.lt_of_lt_of_le (early u m o) (by omega),m⟩,w,o⟩
    · exact fun r _ g z => Nat.lt_of_lt_of_le (early r g z) (components p n).2
    · unfold tested
      rw [a,e,c,d,stable s (by omega)]
      exact run
  have := old s act a
  omega

/-- Relativized Friedberg–Muchnik, with both diagonalizations
against enumeration of the complement from the other joined set. -/
theorem injury (B : Pred) :
    ∃ A D : Pred, CE B A ∧ CE B D ∧
      (∀ e, ¬ ∀ x, ¬ A x ↔ accept (plus B D) e x) ∧
      (∀ e, ¬ ∀ x, ¬ D x ↔ accept (plus B A) e x) := by
  refine ⟨_,_,enumerable B true,enumerable B false,fun e => ?_,fun e => ?_⟩
  · simpa [side] using diagonal B (pair 0 e)
  · simpa [side] using diagonal B (pair 1 e)

/-- Every oracle has a strictly intermediate relatively enumerable degree. -/
theorem intermediate (B : Pred) :
    ∃ S, CE B S ∧ Strict B S ∧ Strict S (jump B) := by
  obtain ⟨A,D,a,d,f,g⟩ := injury B
  exact ⟨_,between a d f g⟩

end TLCA18.History
