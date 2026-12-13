import Kleene

/-! Compare two uniform Σ₂ queries. The universal input names a test
and a claimed witness. Either refute it or give a witness on the right. -/
namespace TLCA18.Ber
open Index Levels

variable {f g : Nat → Input}

def implies (f g : Nat → Input) (e : Nat) :=
  ∀ i, (∃ j, ∀ k, f e i j k = true) → ∃ j, ∀ k, g e i j k = true

theorem implication (a : MatrixPR f) (b : MatrixPR g) : Normal₃ (implies f g) := by
  refine ⟨fun e i j k => !(f e (L i) (R i) (L j)) || g e (L i) (R j) k,?_,?_⟩
  · unfold MatrixPR
    numeric [a.applyAt,b.applyAt]
  · intro e
    constructor
    · intro h i
      by_cases good : ∀ t, f e (L i) (R i) t = true
      · obtain ⟨j,d⟩ := h (L i) ⟨_,good⟩
        exact ⟨pair 0 j,fun k => by simp [d]⟩
      · have bad : ∃ t, f e (L i) (R i) t = false := by
          apply Classical.byContradiction
          exact fun n => good (fun t => by
            cases r : f e (L i) (R i) t with
            | true => rfl
            | false => exact (n ⟨t,r⟩).elim)
        obtain ⟨t,d⟩ := bad
        exact ⟨pair t 0,fun k => by simp [d]⟩
    · rintro h i ⟨j,d⟩
      obtain ⟨s,v⟩ := h (pair i j)
      exact ⟨R s,fun t => by simpa [d] using v t⟩

theorem equalTests (a : MatrixPR f) (b : MatrixPR g) :
    Pi₃ (fun e => ∀ i, (∃ j, ∀ k, f e i j k = true) ↔ ∃ j, ∀ k, g e i j k = true) := by
  have eq : (fun e => ∀ i, (∃ j, ∀ k, f e i j k = true) ↔ ∃ j, ∀ k, g e i j k = true) =
      (fun e => implies f g e ∧ implies g f e) := by
    funext e
    exact propext ⟨fun h => ⟨fun i => (h i).mp,fun i => (h i).mpr⟩,
      fun h i => ⟨h.1 i,h.2 i⟩⟩
  rw [eq]
  exact normal₃.mpr ((implication a b).and (implication b a))

end TLCA18.Ber
