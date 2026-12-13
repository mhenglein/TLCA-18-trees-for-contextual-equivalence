import HitFrame
import HitData
import DivergentClosure

/-! The observation on Series.Twin is auxiliary. Its old parameter
accepts only the identity among numerals, so it cannot see any marked
cell. The actual observation in HitFrame accepts both markers. -/
namespace TLCA18.Hits
open Interaction T Index Ber Degree Series Ribbon

def system (s : Store) : System := ⟨blank,s.tape,s.tapeP⟩

variable {s : Store} {n e i k g : Nat} {p q u : T}

theorem cellClosed (s : Store) (n) : (cell s n).Closed :=
  ((s.closed _).app (Labels.numeralClosed _)).app (Labels.numeralClosed _)

theorem cellDark (s : Store) (n) : ¬ CanLam (cell s n) :=
  app_not_lam (app_not_lam (s.dark _))

theorem cellTop (s : Store) (n) : Top (cell s n) :=
  ⟨_,.refl,app_not_lam (s.dark _)⟩

theorem hidden (s : Store) (n) : ¬ Series.AnswerX (system s) (cell s n) := by
  intro a
  obtain ⟨_,r,x⟩ := ((Divergent.permanent (app_not_lam (s.dark n))).mp a).2
  rw [(Labels.numeralNormal _).rigid r] at x
  rcases Series.inspectX x with y|⟨_,_,_,_,_,y,_⟩
  · exact Tagged.nonzero y.symm
  · cases y

theorem run (s : Store) (b e) :
    Tape (s.tape b e) (fun k => cell s (pair b (pair e k))) := by
  simpa only [cell,right] using s.run b e

theorem linked (s : Store) (e k) :
    Route (system s) allow (cell s (pair 0 (pair e k))) (cell s (pair 1 (pair e k))) := by
  have proj (b) := ((run s b e).select (fun _ => cellClosed _ _) k).red
  have step : Route (system s) allow ((selectRow k).fill (s.tape 0 e 0) id)
      ((selectRow k).fill (s.tape 1 e 0) id) := by
    obtain ⟨l,d⟩ := covers (selectRow k)
    rw [← d,plugging,plugging,(s.run 0 e).closed 0 |>.ren,(s.run 1 e).closed 0 |>.ren]
    exact (routeTapes (system s) e 0).wrap l
  exact (Route.beta (proj 0)).2.trans (step.trans (Route.beta (proj 1)).1)

def matching (s : Store) (e : Nat) : Twin (system s) where
  A := s.tape 0 e
  C := s.tape 1 e
  B := fun k => cell s (pair 0 (pair e k))
  D := fun k => cell s (pair 1 (pair e k))
  left := run s 0 e
  right := run s 1 e
  cells := fun _ => ⟨cellClosed _ _,cellClosed _ _,cellDark _ _,cellDark _ _,
    ⟨fun _ => cellTop _ _,fun _ => cellTop _ _⟩,
    ⟨fun h => (hidden _ _ h).elim,fun h => (hidden _ _ h).elim⟩⟩
  linkC := linked s e
  linkT := routeTapes (system s) e

end TLCA18.Hits
