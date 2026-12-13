import Interaction
import Universal
import Finite
import Classification
import ConsequencesX
import Labels
import Recognition
import Complexity
import Upper
import Levels
import Diagonal
import Coding
import Sites
import Branches
import UnboundedSearch
import Obstructions
import Basis
import Representation

/-! Scope checks for Xuyang Peng's Interaction.main. No new solution is asserted. -/
namespace TLCA18
open Interaction

/-- Ordinary finite beta steps in every position. -/
def success (P : T → Prop) (t : T) := ∃ u, Steps Beta t u ∧ P u

def agrees (P : T → Prop) (M N : T) :=
  ∀ C : Context, success P (C.named M id) ↔ success P (C.named N id)

theorem compare (P : T → Prop) (M N : T) :
    agrees P M N ↔ NamedEquiv (Reaches P) M N := by
  simp only [agrees, success, NamedEquiv, Reaches, reduction]

theorem weak (M N : T) :
    agrees WeakForm M N ↔ response .weak M = response .weak N :=
  (compare _ M N).trans (Interaction.main .weak M N)

theorem top (M N : T) :
    agrees TopForm M N ↔ response .top M = response .top N :=
  (compare _ M N).trans (Interaction.main .top M N)

theorem strong (M N : T) :
    agrees (Active (fun _ => True)) M N ↔ response .strong M = response .strong N :=
  (compare _ M N).trans (Interaction.main .strong M N)

theorem relative (X : T → Prop) (M N : T) :
    agrees (Active X) M N ↔ response (.active X) M = response (.active X) N :=
  (compare _ M N).trans (Interaction.main (.active X) M N)

theorem head (M N : T) :
    agrees HeadForm M N ↔ response .head M = response .head N :=
  (compare _ M N).trans (Interaction.main .head M N)

/-- A difference at one finite address suffices, even for arbitrary X. -/
theorem separator (m : Mode) (M N : T) (w : List Answer)
    (diff : response m M w ≠ response m N w) :
    ∃ C : Context, ¬ (m.obs (C.named M id) ↔ m.obs (C.named N id)) := by
  apply Classical.byContradiction
  intro h
  exact diff (congrFun ((Interaction.main m M N).mp
    (fun C => Classical.byContradiction fun ne => h ⟨C,ne⟩)) w)

/-- Every mode accepts one closed input and rejects another. -/
theorem nontrivial (m : Mode) : response m m.good ≠ response m m.bad := by
  intro h
  have e := (Interaction.main m _ _).mpr h .hole
  simp only [Context.named, T.ren_id] at e
  exact m.probes.2.2.2 (e.mp m.probes.2.2.1)

/-- Both sides see name 7. Name 3 remains free through two binders. -/
theorem capture :
    (Context.bind 7 (.bind 7 (.left .hole (.var 7)))).named
      (.app (.var 7) (.var 3)) id =
    .lam (.lam (.app (.app (.var 0) (.var 5)) (.var 0))) := by rfl

theorem parameter :
    Red (ident ⬝ ident) ident ∧
      ¬ agrees (Active (· = ident ⬝ ident)) (ident ⬝ ident) ident :=
  ⟨redex_parameter.1, fun h => redex_parameter.2 ((relative _ _ _).mp h)⟩

/-- The recovery criterion using only ordinary beta steps in the statement of recovery. -/
theorem recovery (X : T → Prop) :
    (∀ M N, agrees (Active X) M N ↔ ∃ t, Steps Beta M t ∧ Steps Beta N t) ↔
      Classification.Returns X ∧ Classification.Separates X := by
  simp only [compare,← reduction]
  exact Classification.classify X

end TLCA18
