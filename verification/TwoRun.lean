import TwoAttempts

/-! The finite history test from WitnessRun specialized to the new
transition. Even a stopped wait contributes a finite transition. -/
namespace TLCA18.Two
open Index Oracle Divergent Witness

variable {α : Type} [Enc α] {p t : α → Nat} {s : α → State}
  {c : α → Box} {v : α → Reg}

theorem startCost (y : P p) (b : P c) : Calc (fun x => start (p x) (c x)) := by
  have h := planCost.comp (primitive ((taskP y).mk b))
  exact h.bind (k := fun x a => fire (p x) a.1 a.2)
    (primitive (fireP (y.comp P.self.fst) P.self.snd.fst P.self.snd.snd))

theorem parentCost (k : P t) (y : P p) (z : P v) (b : P c) :
    Calc (fun x => parent (t x) (p x) (v x) (c x)) := by
  have r := z.snd.fst
  have u := z.snd.snd.snd.snd
  have f : P (fun x => nextWait (v x)) :=
    (P.const 2).mk (r.mk ((P.const []).mk z.snd.snd.snd))
  have n : Calc (fun _ : α => rest) := primitive (P.const _)
  exact calcIf (isEq z.fst (P.const 0)) (startCost y b)
    (calcIf (isEq z.fst (P.const 1))
      (seenCost k (taskP y).fst u
        (primitive (fireP y f (editP b r z.snd.snd.fst))) n)
      (calcIf (isEq z.fst (P.const 2))
        (seenCost k (taskP y).snd.fst u
          (primitive (fireP y (P.const done) (editP b r z.snd.snd.snd.fst))) n) n))

theorem visitCost (k : P t) (y : P p) (b : P s) :
    Calc (fun x => visit (t x) (p x) (s x)) :=
  parentCost k y (slotP b y) b.fst

theorem transition :
    Calc (fun x : Nat × State => applyMove x.2 (visit x.1 (L x.1) x.2)) := by
  have y := visitCost (P.self (α := Nat × State)).fst P.self.fst.leftN P.self.snd
  exact y.bind (k := fun x a => applyMove x.2 a)
    (primitive (applyP P.self.fst.snd P.self.snd))

def HistoryOK (n : Nat) (l : Word) :=
  entry l 0 = ((0,[]),[]) ∧ ∀ t, t < n →
    applyMove (entry l t) (visit t (L t) (entry l t)) = entry l (t+1)

theorem historyCost : Semi second (fun x : Nat × Word => HistoryOK x.1 x.2) := by
  apply Semi.and
  · exact (isEq (lookupP P.self.snd (P.const 0)).decode (P.const _)).semi
  · apply bounded (q := fun (x : Nat × Word) t =>
      applyMove (entry x.2 t) (visit t (L t) (entry x.2 t)) = entry x.2 (t+1)) P.self.fst
    have map : P (fun z : (Nat × Word) × Nat =>
        ((z.2,entry z.1.2 z.2),entry z.1.2 (z.2+1))) :=
      (P.self.snd.mk (lookupP P.self.fst.snd P.self.snd).decode).mk
        (lookupP P.self.fst.snd (P.self.snd.plus (P.const 1))).decode
    have ok := Semi.comp Two.transition map
    exact ok

theorem history_iff (t : Nat) (s : State) : run t = s ↔ ∃ l, HistoryOK t l ∧ entry l t = s := by
  constructor
  · rintro rfl
    let l := (List.range (t+1)).map fun i => code (run i)
    have g (i) (d : i ≤ t) : entry l i = run i := by
      simp [l,entry,lookup,List.getElem?_range (Nat.lt_succ_of_le d)]
    refine ⟨l,⟨g 0 (Nat.zero_le _),fun i d => ?_⟩,g t (Nat.le_refl _)⟩
    rw [g i (by omega),g (i+1) d,run]
  · rintro ⟨l,⟨a,f⟩,rfl⟩
    have go (i : Nat) (d : i ≤ t) : run i = entry l i := by
      induction i with
      | zero => exact a.symm
      | succ i ih => rw [run,ih (by omega),f i d]
    exact go t (Nat.le_refl _)

theorem runCostGraph : Calc run := by
  apply Semi.congr _ (fun z : Nat × State => (history_iff z.1 z.2).symm)
  apply someCode (r := fun (z : Nat × State) l => HistoryOK z.1 l ∧ entry l z.1 = z.2)
  exact (historyCost.comp (P.self.fst.fst.mk P.self.snd)).and
    (isEq (lookupP P.self.snd P.self.fst.fst).decode P.self.fst.snd).semi


variable {z : α → Nat}

theorem stateTest {q : α → State → Prop} (k : P t)
    (h : Testable (fun y : α × State => q y.1 y.2)) :
    Semi second (fun x => q x (run (t x))) := by
  apply (someCode (r := fun x s => run (t x) = s ∧ q x s)
    ((Semi.comp runCostGraph ((k.comp P.self.fst).mk P.self.snd)).and h.semi)).congr
  intro x
  simp

theorem presence (k : P t) (a : P z) : Semi second (fun x => present (t x) (z x)) :=
  stateTest (q := fun x s => z x ∈ s.1.2) k (memCheck (a.comp P.self.fst) P.self.snd.fst.snd)

theorem absence (k : P t) (a : P z) : Semi second (fun x => ¬ present (t x) (z x)) :=
  stateTest (q := fun x s => ¬ z x ∈ s.1.2) k
    (memCheck (a.comp P.self.fst) P.self.snd.fst.snd).neg

theorem enteredCost : CE second entered :=
  ce_iff.mpr (project (q := fun z t => present t z) (presence P.self.snd P.self.fst))

theorem lostCost : CE second lost := by
  apply ce_iff.mpr
  apply project (q := fun z s => ∃ t, s ≤ t ∧ present s z ∧ ¬ present t z)
  apply project (q := fun (z : Nat × Nat) t =>
    z.2 ≤ t ∧ present z.2 z.1 ∧ ¬ present t z.1)
  exact (leCheck P.self.fst.snd P.self.snd).semi.and
    ((presence P.self.fst.snd P.self.fst.fst).and (absence P.self.snd P.self.fst.fst))

theorem tableCost : Difference second table :=
  ⟨entered,lost,enteredCost,lostCost,fun _ => Iff.rfl⟩

end TLCA18.Two
