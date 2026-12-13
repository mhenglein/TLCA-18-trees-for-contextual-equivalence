import DivergentCodes

/-! Uniform costs of the finite tests. -/
namespace TLCA18.Divergent
open Interaction T Index Oracle Ber

abbrev first := jump zero

variable {α β : Type} [Enc α] [Enc β] {B : Pred} {X : T → Prop}
  {p q : α → T} {l : α → List T} {Q U : α → Prop}

theorem someCode [Full β] {r : α → β → Prop} (h : Semi B (fun z : α × β => r z.1 z.2)) :
    Semi B (fun x => ∃ y, r x y) := by
  apply (project (q := fun x i => r x (read i)) (h.comp (P.self.fst.mk P.self.snd.decode))).congr
  intro x
  exact ⟨fun ⟨_,g⟩ => ⟨_,g⟩,fun ⟨y,g⟩ => ⟨code y,by simpa using g⟩⟩

theorem liftSemi (h : Semi B Q) : Semi (jump B) Q := h.change (jumpStrict B).1

theorem refuse [Full α] (h : Semi B Q) : Semi (jump B) (fun x => ¬ Q x) := by
  have g : CE B (fun n => Q (read n)) := ce_iff.mpr (h.comp P.self.decode)
  apply ((ce_iff.mp g.leJump.2).comp P.self.encode).congr
  intro x
  simp [neg]

theorem mismatch [Full α] (h : Semi B Q) (g : Semi B U) :
    Semi (jump B) (fun x => ¬ (Q x ↔ U x)) := by
  apply (((liftSemi h).and (refuse g)).or ((liftSemi g).and (refuse h))).congr
  intro x
  grind

theorem runCost (a : P p) (b : P q) : Semi zero (fun x => Hs (p x) (q x)) := by
  apply (project (q := fun x i => decide (run (p x) i = q x) = true)
    (basic ((runP.comp ((a.comp P.self.fst).mk P.self.snd)).test (b.comp P.self.fst)))).congr
  intro x
  simp [runIff]

theorem redCost (a : P p) (b : P q) : Semi zero (fun x => Red (p x) (q x)) := by
  apply (project (q := fun x i => decide (q x ∈ wave (p x) i) = true)
    (basic ((b.comp P.self.fst).mem ((a.comp P.self.fst).waveN P.self.snd)))).congr
  intro x
  simp only [decide_eq_true_eq]
  exact ⟨fun ⟨_,g⟩ => wave_sound g,wave_complete⟩

theorem weakCost (a : P p) : Semi zero (fun x => Weak (p x)) := by
  have g : Semi zero WeakForm := by
    have m : Semi zero Neutral :=
      (basic (neutralP.test (P.const 1))).congr (fun _ => by simp [neutralIff])
    refine m.or ?_
    apply someCode (r := fun p b => p = lam b)
    exact (basic (P.self.fst.test P.self.snd.lam)).congr (fun _ => by simp)
  apply someCode (r := fun x u => Red (p x) u ∧ WeakForm u)
  exact (redCost (a.comp P.self.fst) P.self.snd).and (g.comp P.self.snd)

theorem reachCost (d : Enumerable X) (a : P p) : Semi zero (fun x => Reaches X (p x)) := by
  obtain ⟨f,k,w⟩ := d
  have g : Semi zero X := (project (q := fun p i => f p i = true) (basic k)).congr
    (fun p => (w p).symm)
  apply someCode (r := fun x u => Red (p x) u ∧ X u)
  exact (redCost (a.comp P.self.fst) P.self.snd).and (g.comp P.self.snd)

theorem rootCost : Semi second Root := by
  have one : Semi zero (fun z : T × Nat => ∃ l, !(topAt z.1 z.2 l) = true) :=
    project (q := fun (z : T × Nat) l => !(topAt z.1 z.2 l) = true)
      (basic (topAtP.comp (P.self.fst.fst.mk (P.self.fst.snd.mk P.self.snd))).neg)
  apply (refuse (project (q := fun t i => ¬ ∃ l, !(topAt t i l) = true) (refuse one))).congr
  intro t
  simp [rootTest]

theorem floorCost (a : P p) (b : P l) : Semi second (fun x => Floor (p x) (l x)) := by
  apply Semi.congr _ (fun x => (floorIff (p := p x) (l := l x)).symm)
  apply someCode (r := fun x u => Root u ∧ Hs (p x) (rebuild u (l x)))
  exact (rootCost.comp P.self.snd).and (liftSemi (liftSemi
    (runCost (a.comp P.self.fst) (rebuildP.comp (P.self.snd.mk (b.comp P.self.fst))))))

end TLCA18.Divergent
