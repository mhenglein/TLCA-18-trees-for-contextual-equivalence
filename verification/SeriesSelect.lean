import SeriesRefine

/-! The selected pair agrees exactly on negative inputs. The forward
direction uses only a finite projection context for each index. -/
namespace TLCA18.Series
open Interaction T Index Ber Degree Oracle UniqueRows

def Marks (w : System) (D : Pred) := ∀ i k,
  (AnswerX w (labels w 0 i k) ↔ AnswerX w (labels w 1 i k)) ↔
    ¬ winner D (pair i k)

variable {w : System} {D F : Pred}

theorem startEq (r : Runs w) (a : Marks w D)
    (s : Safe w (answersAt (clearFrom D))) (row : ∀ i, F i ↔ ∃ k, ¬ D (pair i k)) (i) :
    EqX w (w.tape 0 i 0) (w.tape 1 i 0) ↔ ¬ F i := by
  have y := (row i).trans (winnerIff i)
  constructor
  · intro h f
    obtain ⟨k,d⟩ := y.mp f
    have eq := (named_equiv (.active (parameter w))).mp h
    exact (a i k).mp ((r 0 i).read (O := AnswerX w) (fun e => betaX e.red)
      (fun _ => w.m.closed _) (r 1 i) (fun _ => w.m.closed _) eq k) d
  · intro f
    have z : clearFrom D (pair i 0) :=
      clear_iff.mpr fun j _ c => f (y.mpr ⟨j,c⟩)
    exact (s i 0 ((bit_true _).mpr z)).2.2

def startCode (w : System) (i : Nat) :=
  pair (code (w.tape 0 i 0)) (code (w.tape 1 i 0))

theorem startP (w : System) : P (startCode w) := by
  have h (b : Nat) : P (fun i => code (w.tape b i 0)) :=
    (w.eff.comp ((P.const b).mk (P.self.mk (P.const 0)))).encode
  exact (h 0).pairing (h 1)

theorem reduceBack (r : Runs w) (a : Marks w D)
    (s : Safe w (answersAt (clearFrom D))) (row : ∀ i, F i ↔ ∃ k, ¬ D (pair i k)) :
    ManyOne F (neg (Ber.AtPair (EqX w))) := by
  refine ⟨startCode w,(startP w).num.computable,fun i => ?_⟩
  simp only [neg,Ber.AtPair,startCode,left,right,Index.recover,startEq r a s row]
  exact ⟨fun x n => n x,Classical.byContradiction⟩

theorem compareAll (r : Runs w) (a : Marks w D) (s : Safe w (answersAt (clearFrom D)))
    (row : ∀ i, F i ↔ ∃ k, ¬ D (pair i k)) (base : Reduces second F) (d : Reduces D F)
    (cell : Reduces (cellBits w) F) :
    ManyOne F (neg (Problem (decideX w))) ∧ Reduces (Problem (decideX w)) F := by
  rw [transferred]
  exact ⟨reduceBack r a s row,
    upper w base cell (tailLe d row).flip s (refinement D r)⟩

end TLCA18.Series
