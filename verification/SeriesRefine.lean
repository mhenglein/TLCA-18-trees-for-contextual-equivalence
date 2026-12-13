import SeriesCompare
import UniqueTower

/-! A row has at most one mismatch. This allows every unrestricted
exchange to be replaced by finitely many cell exchanges and a single
exchange of tails on which all remaining answers agree. -/
namespace TLCA18.Series
open Interaction T Index Ber Degree Oracle UniqueRows

def labels (w : System) (b i k : Nat) := w.m.term (pair (pair b i) k)
def Runs (w : System) := ∀ b i, Tape (w.tape b i) (labels w b i)
def clearFrom (D : Pred) := neg (tail (winner D))

theorem clear_iff {D : Pred} {i k : Nat} :
    clearFrom D (pair i k) ↔ ∀ j, k ≤ j → ¬ winner D (pair i j) := by
  simp [clearFrom,neg,tail]

variable {w : System} {g : Gate} {D : Pred} {i j k : Nat}

theorem peel (r : Runs w)
    (h : Route w g (w.tape 0 i (k+1)) (w.tape 1 i (k+1))) :
    Route w g (w.tape 0 i k) (w.tape 1 i k) := by
  have a := ((r 0 i).step k).red
  have b := ((r 1 i).step k).red
  have d : Route w g (labels w 0 i k) (labels w 1 i k) :=
    Route.cell w (pair (pair 0 i) k) (pair (pair 1 i) k) []
  exact (Route.beta a).1.trans
    ((((Route.refl (.var 0)).app d).app h).lam.trans (Route.beta b).2)

theorem peelTo (r : Runs w) (e : k ≤ j)
    (h : Route w g (w.tape 0 i j) (w.tape 1 i j)) :
    Route w g (w.tape 0 i k) (w.tape 1 i k) := by
  induction e with
  | refl => exact h
  | step e ih => exact ih (peel r h)

theorem suffixRoute (D : Pred) (r : Runs w) (i k : Nat) :
    Route w (answersAt (clearFrom D)) (w.tape 0 i k) (w.tape 1 i k) := by
  have direct (j) (d : clearFrom D (pair i j)) :
      Route w (answersAt (clearFrom D)) (w.tape 0 i j) (w.tape 1 i j) :=
    (Route.swap w [] (i := i) (k := j) (g := answersAt (clearFrom D))
      ((bit_true _).mpr d)).1
  by_cases h : clearFrom D (pair i k)
  · exact direct _ h
  · have x : tail (winner D) (pair i k) := Classical.byContradiction h
    simp only [tail,left,right] at x
    obtain ⟨j,e,d⟩ := x
    refine peelTo r (j := j+1) (by omega) (direct _ (clear_iff.mpr ?_))
    intro n b t
    have := unique d t
    omega

theorem refinement (D : Pred) (r : Runs w) : Refines w (answersAt (clearFrom D)) := by
  intro p q h
  refine h.ind (r := Route w (answersAt (clearFrom D))) Route.refl Route.trans
    (fun d => plain d) ?_
  intro i k l _
  have d := (suffixRoute D r i k).wrap l
  exact ⟨d,d.symm⟩

end TLCA18.Series
