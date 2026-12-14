import WitnessCompute

/-! An effective transition function, then a finite certificate of its
iteration. The two entry and loss enumerations both use only B. -/
namespace TLCA18.Witness
open Index Oracle Divergent

variable {α : Type} [Enc α] [Full α] {p r t : α → Nat} {s : α → State}
  {c : α → Box} {a : α → StartData} {v : α → Reg}

theorem beginCost (y : P p) (k : P r) (g : P a) : Calc (fun x => beginAt (p x) (r x) (a x)) := by
  have n := pickCost (q := fun x => cycle (task (p x)) (r x) (a x).1)
    (cycleCost (taskP (y.comp P.self.fst)) (k.comp P.self.fst)
      (g.fst.comp P.self.fst) P.self.snd)
  apply n.bind (k := fun x i => if i = 0 then
    fire (p x) (grow (r x) (a x).2) (edit (a x).1 (r x) [0])
    else fire (p x) (waiting (r x) (chosen i)) (edit (chosen i : CycleData).1 (r x)
      (chosen i : CycleData).2.1))
  have i := k.comp (P.self (α := α × Nat)).fst
  have z : P (fun x : α × Nat => (chosen x.2 : CycleData)) := chosenP P.self.snd
  apply calcIf (isEq P.self.snd (P.const 0))
  · exact primitive (fireP (y.comp P.self.fst) ((P.const 3).mk
      (i.mk ((g.snd.comp P.self.fst).mk (P.const ([],0)))))
        (editP (g.fst.comp P.self.fst) i (P.const [0])))
  · exact primitive (fireP (y.comp P.self.fst) ((P.const 1).mk (i.mk z.snd.snd))
      (editP z.fst i z.snd.fst))

theorem startCost (y : P p) (b : P c) : Calc (fun x => start (p x) (c x)) := by
  have n := pickCost (q := fun x => initial (task (p x)) (c x).1 (reserve (c x)))
    (initialCost (taskP (y.comp P.self.fst)) (b.fst.comp P.self.fst)
      (reserveP (b.comp P.self.fst)) P.self.snd)
  apply n.bind (k := fun x i => if i = 0 then fire (p x) done (reserve (c x))
    else beginAt (p x) (c x).1 (chosen i))
  exact calcIf (isEq P.self.snd (P.const 0))
    (primitive (fireP (y.comp P.self.fst) (P.const _) (reserveP (b.comp P.self.fst))))
    (beginCost (y.comp P.self.fst) (b.fst.comp P.self.fst) (chosenP P.self.snd))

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

theorem childCost (y : P p) (z : P v) (b : P c) :
    Calc (fun x => child (p x) (v x) (c x)) := by
  have n := pickCost (q := fun x => trial (task (p x)) (atRow (v x)) (data (v x)) (c x))
    (trialCost (taskP (y.comp P.self.fst)) (z.snd.fst.comp P.self.fst)
      (z.snd.snd.fst.comp P.self.fst) (b.comp P.self.fst) P.self.snd)
  apply n.bind (k := fun x i => if i = 0 then fire (base (p x)) done (stop (c x) (atRow (v x)))
    else fire (p x) done (add (c x) (atRow (v x)) (chosen i)))
  have a : P (fun x : α × Nat => (chosen x.2 : TestData)) := chosenP P.self.snd
  have r := z.snd.fst.comp (P.self (α := α × Nat)).fst
  have d := b.comp (P.self (α := α × Nat)).fst
  apply calcIf (isEq P.self.snd (P.const 0))
  · exact primitive (fireP (baseP (y.comp P.self.fst)) (P.const done)
      (editP (reserveP d) r (d.fst.cons (P.const []))))
  · exact primitive (fireP (y.comp P.self.fst) (P.const done)
      (editP a.fst r ((colsP d.snd r).append a.snd.fst)))

theorem visitCost (k : P t) (y : P p) (b : P s) :
    Calc (fun x => visit (t x) (p x) (s x)) := by
  have z := slotP b y
  have v := slotP b (baseP y)
  have n : Calc (fun _ : α => rest) := primitive (P.const _)
  exact calcIf (isEq y (baseP y)) (parentCost k y z b.fst)
    (calcIf (isEq z.fst (P.const 0)) (calcIf (isEq v.fst (P.const 3))
      (childCost y v b.fst) n) n)

omit [Full α] in
theorem applyP {a : α → Move} (b : P s) (h : P a) :
    P (fun x => applyMove (s x) (a x)) := by
  have yes := h.fst.test (P.const 0)
  have no := h.snd.snd.mk ((cutP b.snd (h.fst.minus (P.const 1))).append
    (h.snd.fst.encode.cons (P.const [])))
  simpa only [applyMove,update,decide_eq_true_eq] using yes.select b no

theorem transition :
    Calc (fun x : Nat × State => applyMove x.2 (visit x.1 (L x.1) x.2)) := by
  have y := visitCost (P.self (α := Nat × State)).fst P.self.fst.leftN P.self.snd
  exact y.bind (k := fun x a => applyMove x.2 a)
    (primitive (applyP P.self.fst.snd P.self.snd))

def entry (l : Word) (n : Nat) : State := read (lookup l n)

def HistoryOK (n : Nat) (l : Word) :=
  entry l 0 = ((0,[]),[]) ∧ ∀ t, t < n →
    applyMove (entry l t) (visit t (L t) (entry l t)) = entry l (t+1)

theorem historyCost : Semi second (fun x : Nat × Word => HistoryOK x.1 x.2) := by
  apply Semi.and
  · exact (isEq (lookupP P.self.snd (P.const 0)).decode (P.const _)).semi
  · apply bounded (q := fun (x : Nat × Word) t =>
      applyMove (entry x.2 t) (visit t (L t) (entry x.2 t)) = entry x.2 (t+1)) P.self.fst
    exact Semi.comp transition ((P.self.snd.mk (lookupP P.self.fst.snd P.self.snd).decode).mk
      (lookupP P.self.fst.snd (P.self.snd.plus (P.const 1))).decode)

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

end TLCA18.Witness
