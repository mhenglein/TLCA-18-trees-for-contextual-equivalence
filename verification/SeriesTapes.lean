import SeriesData
import SeriesSelect

/-! Apply the bank observation only after the parameter has been
constructed. No bit is needed to compute the parameter. -/
namespace TLCA18.Series
open Interaction T Index Ber Degree Oracle UniqueRows

variable {D F : Pred} {i k : Nat}

def Supply.system (s : Supply D) : System := ⟨s.m,s.tape,s.eff⟩

theorem Supply.runs (s : Supply D) : Runs s.system := s.run

theorem Supply.observed (s : Supply D) : cellBits s.system = s.bits :=
  funext fun z => propext (s.obs (parameter s.system) (.inl rfl) z)

theorem Supply.marks (s : Supply D) : Marks s.system D := by
  intro i k
  change (cellBits s.system (pair (pair 0 i) k) ↔
    cellBits s.system (pair (pair 1 i) k)) ↔ _
  rw [s.observed]
  exact s.same i k

theorem Supply.cells (s : Supply D) (u : clearFrom D (pair i k)) (n : Nat) :
    Ber.Cell (AnswerX s.system) (labels s.system 0 i (k+n)) (labels s.system 1 i (k+n)) :=
  ⟨s.m.closed _,s.m.closed _,s.m.dark _,s.m.dark _,
    ⟨fun _ => s.top _,fun _ => s.top _⟩,
    (s.marks i _).mpr (clear_iff.mp u _ (Nat.le_add_right _ _))⟩

theorem later {A B} (a : Tape A B) (k : Nat) :
    Tape (fun n => A (k+n)) (fun n => B (k+n)) :=
  ⟨fun _ => a.closed _,fun _ => a.app _,fun n => a.step (k+n)⟩

theorem routeCells (w : System) (i k : Nat) :
    Route w allow (labels w 0 i k) (labels w 1 i k) :=
  Route.cell w (pair (pair 0 i) k) (pair (pair 1 i) k) []

theorem routeTapes (w : System) (i k : Nat) :
    Route w allow (w.tape 0 i k) (w.tape 1 i k) :=
  (Route.swap w (g := allow) (i := i) (k := k) [] rfl).1

end TLCA18.Series
