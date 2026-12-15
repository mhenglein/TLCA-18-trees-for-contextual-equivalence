import TwoTests

/-! One jump suffices for the entire finite action. Failure of an
H-search is tested before taking existential witnesses at B. -/
namespace TLCA18.Two
open Index Oracle Divergent Witness

variable {α β : Type} [Enc α] [Enc β] [Full α] [Full β]
  {e : α → Ticket} {r j : α → Nat} {w : α → Word} {c d y : α → Box}

/-- One of the two ways to finish on a fixed extension and first column. -/
def FinalAt (e : Ticket) (r : Nat) (w : Word) (d y : Box) (j : Nat) :=
  ((¬ ∃ v, Shot e r w d j v) ∧ y = edit d r [j]) ∨
  ∃ k z t, k < d.1 ∧ j ≠ k ∧ L z = L t ∧ Report e r w d j z ∧
    Report e r w d k t ∧ y = edit d r [j,k]

theorem finalCost (u : P e) (v : P r) (l : P w) (p : P d) (b : P y) (a : P j) :
    Semi second (fun x => FinalAt (e x) (r x) (w x) (d x) (y x) (j x)) := by
  have fail := refuse (someCode (r := fun x s => Shot (e x) (r x) (w x) (d x) (j x) s)
    (shotTest (u.comp P.self.fst) (v.comp P.self.fst) (l.comp P.self.fst)
      (p.comp P.self.fst) (a.comp P.self.fst) P.self.snd))
  apply Semi.or (fail.and (isEq b (editP p v (a.cons (P.const [])))).semi)
  apply project (q := fun x k => ∃ z t, k < (d x).1 ∧ j x ≠ k ∧ L z = L t ∧
    Report (e x) (r x) (w x) (d x) (j x) z ∧ Report (e x) (r x) (w x) (d x) k t ∧
    y x = edit (d x) (r x) [j x,k])
  apply project (q := fun (x : α × Nat) z => ∃ t, x.2 < (d x.1).1 ∧ j x.1 ≠ x.2 ∧ L z = L t ∧
    Report (e x.1) (r x.1) (w x.1) (d x.1) (j x.1) z ∧
    Report (e x.1) (r x.1) (w x.1) (d x.1) x.2 t ∧ y x.1 = edit (d x.1) (r x.1) [j x.1,x.2])
  apply project (q := fun (x : (α × Nat) × Nat) t =>
    x.1.2 < (d x.1.1).1 ∧ j x.1.1 ≠ x.1.2 ∧ L x.2 = L t ∧
    Report (e x.1.1) (r x.1.1) (w x.1.1) (d x.1.1) (j x.1.1) x.2 ∧
    Report (e x.1.1) (r x.1.1) (w x.1.1) (d x.1.1) x.1.2 t ∧
    y x.1.1 = edit (d x.1.1) (r x.1.1) [j x.1.1,x.1.2])
  have x := P.self (α := ((α × Nat) × Nat) × Nat)
  have i := x.fst.fst.fst
  have k := x.fst.fst.snd
  apply liftSemi
  exact (ltCheck k (p.fst.comp i)).semi.and ((isEq (a.comp i) k).neg.semi.and
    ((isEq x.fst.snd.leftN x.snd.leftN).semi.and ((reportTest (u.comp i) (v.comp i) (l.comp i) (p.comp i) (a.comp i) x.fst.snd).and
    ((reportTest (u.comp i) (v.comp i) (l.comp i) (p.comp i) k x.snd).and (isEq (b.comp i)
      (editP (p.comp i) (v.comp i) ((a.comp i).cons (k.cons (P.const []))))).semi))))

theorem finishCost (u : P e) (v : P r) (l : P w) (p : P c) (b : P y) :
    Semi second (fun x => Finish (e x) (r x) (w x) (c x) (y x)) := by
  apply someCode (r := fun x d => Fit (r x) (c x) d ∧
    ∃ j, j < d.1 ∧ FinalAt (e x) (r x) (w x) d (y x) j)
  apply Semi.and (fitCheck (v.comp P.self.fst) (p.comp P.self.fst) P.self.snd).semi
  apply project (q := fun (x : α × Box) j => j < x.2.1 ∧
    FinalAt (e x.1) (r x.1) (w x.1) x.2 (y x.1) j)
  have i := (P.self (α := (α × Box) × Nat)).fst.fst
  exact (ltCheck P.self.snd P.self.fst.snd.fst).semi.and
    (finalCost (u.comp i) (v.comp i) (l.comp i) P.self.fst.snd (b.comp i) P.self.snd)

theorem outcomeCost {o : α → Output} (u : P e) (p : P c) (b : P o) :
    Semi second (fun x => Outcome (e x) (c x) (o x)) := by
  have init := startTest (u.comp P.self.fst) (p.fst.comp P.self.fst)
    (reserveP (p.comp P.self.fst)) (P.self (α := α × StartData)).snd
  have fail := refuse (someCode (r := fun x a => Start (e x) (c x).1 (reserve (c x)) a) init)
  apply Semi.or (fail.and (isEq b ((P.const done).mk (reserveP p))).semi)
  apply someCode (r := fun x a => Start (e x) (c x).1 (reserve (c x)) a ∧
    ((∃ v, Loop (e x) (c x).1 a.1 v ∧ o x = (waiting (c x).1 v,edit v.1 (c x).1 v.2.1)) ∨
      ((¬ ∃ v, Loop (e x) (c x).1 a.1 v) ∧ (o x).1 = done ∧
        Finish (e x) (c x).1 a.2 a.1 (o x).2)))
  apply Semi.and (liftSemi init)
  have x := P.self (α := (α × StartData) × CycleData)
  have r := p.fst.comp x.fst.fst
  have test := loopTest (u.comp x.fst.fst) r x.fst.snd.fst x.snd
  apply Semi.or
  · apply liftSemi
    apply someCode (r := fun (z : α × StartData) v => Loop (e z.1) (c z.1).1 z.2.1 v ∧
      o z.1 = (waiting (c z.1).1 v,edit v.1 (c z.1).1 v.2.1))
    exact test.and (isEq (b.comp x.fst.fst)
      (((P.const 1).mk (r.mk x.snd.snd.snd)).mk (editP x.snd.fst r x.snd.snd.fst))).semi
  · have none := refuse (someCode
      (r := fun (z : α × StartData) v => Loop (e z.1) (c z.1).1 z.2.1 v) test)
    exact none.and ((isEq (b.fst.comp P.self.fst) (P.const done)).semi.and
      (finishCost (u.comp P.self.fst) (p.fst.comp P.self.fst) P.self.snd.snd
        P.self.snd.fst (b.snd.comp P.self.fst)))

/- Choose the first successful (output, stage) code, not the least
eventually successful output. The latter would cost another jump. -/
omit [Full α] in
theorem selectTotal {q : α → β → Prop}
    (h : Semi second (fun x : α × β => q x.1 x.2)) (t : ∀ x, ∃ y, q x y) :
    ∃ f, Calc f ∧ ∀ x, q x (f x) := by
  obtain ⟨g,p,a,b⟩ := h
  let check (x : α) (i : Nat) := g ((x,read (L i)),prefixOf second (R i)) = true
  have test {g' : Test (α × β)} (u : P g') : Semi second
      (fun z : α × Nat => g' ((z.1,read (L z.2)),prefixOf second (R z.2)) = true) := by
    apply finiteTest (f := fun z => decide (R z.1.2 = z.2.length) &&
      g' ((z.1.1,read (L z.1.2)),z.2))
    · exact (P.self.fst.snd.rightN.test (lengthP P.self.snd)).conj
        (u.comp ((P.self.fst.fst.mk P.self.fst.snd.leftN.decode).mk P.self.snd))
    intro z
    simp [length_prefix,eq_comm (a := R z.2)]
  have ok : Semi second (fun z : α × Nat => check z.1 z.2) := test p
  have no : Semi second (fun z : α × Nat => ¬ check z.1 z.2) :=
    (test p.neg).congr (by simp [check])
  have total (x) : ∃ i, check x i ∧ ∀ j, j < i → ¬ check x j := by
    apply Generic.least
    obtain ⟨y,v⟩ := t x
    obtain ⟨s,k⟩ := b (x,y) v
    exact ⟨pair (code y) s,by simpa [check] using k s (Nat.le_refl _)⟩
  let f x := Classical.choose (total x)
  have win (x) : check x (f x) ∧ ∀ j, j < f x → ¬ check x j := Classical.choose_spec (total x)
  have fn : Calc f := by
    have earlier := bounded (q := fun (x : α × Nat) j => ¬ check x.1 j)
      P.self.snd (no.comp (P.self.fst.fst.mk P.self.snd))
    apply (ok.and earlier).congr
    rintro ⟨x,i⟩
    change check x i ∧ (∀ j, j < i → ¬ check x j) ↔ f x = i
    constructor
    · rintro ⟨w,l⟩
      exact Nat.le_antisymm (Nat.le_of_not_gt fun r => (win x).2 i r w)
        (Nat.le_of_not_gt fun r => l _ r (win x).1)
    · rintro rfl; exact win x
  exact ⟨fun x => read (L (f x)),(primitive P.self.leftN.decode).comp fn,
    fun x => a (x,_) _ (win x).1⟩

theorem planner : ∃ f : Ticket × Box → Output, Calc f ∧ ∀ x, Outcome x.1 x.2 (f x) :=
  selectTotal (q := fun (x : Ticket × Box) y => Outcome x.1 x.2 y)
    (outcomeCost P.self.fst.fst P.self.fst.snd P.self.snd) (fun _ => outcomeExists _ _)

noncomputable def plan := Classical.choose planner

theorem planCost : Calc plan := (Classical.choose_spec planner).1
theorem planSpec (e c) : Outcome e c (plan (e,c)) := (Classical.choose_spec planner).2 (e,c)

end TLCA18.Two
