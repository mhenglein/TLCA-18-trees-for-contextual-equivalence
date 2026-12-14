import WitnessChanges

/-! A three-change presentation of the exact representative and
strict inequalities on either side of its degree. -/
namespace TLCA18.Witness
open Index Oracle Divergent

variable {α : Type} [Enc α] {t z : α → Nat} {B F G : Pred}

theorem occupiedCost (k : P t) (a : P z) : Semi second (fun x => occupied (t x) (z x)) :=
  stateTest (q := fun x s => dom (points s.1.2) (z x)) k
    (domCheck P.self.snd.fst.snd (a.comp P.self.fst))

theorem vacantCost (k : P t) (a : P z) : Semi second (fun x => ¬ occupied (t x) (z x)) :=
  stateTest (q := fun x s => ¬ dom (points s.1.2) (z x)) k
    (domCheck P.self.snd.fst.snd (a.comp P.self.fst)).neg

theorem roseCost : CE second rose :=
  ce_iff.mpr (project (q := fun i t => occupied t i) (occupiedCost P.self.snd P.self.fst))

theorem fellCost : CE second fell := by
  apply ce_iff.mpr
  apply project (q := fun i s => ∃ t, s ≤ t ∧ occupied s i ∧ ¬ occupied t i)
  apply project (q := fun (z : Nat × Nat) t =>
    z.2 ≤ t ∧ occupied z.2 z.1 ∧ ¬ occupied t z.1)
  exact (leCheck P.self.fst.snd P.self.snd).semi.and
    ((occupiedCost P.self.fst.snd P.self.fst.fst).and (vacantCost P.self.snd P.self.fst.fst))

theorem againCost : CE second roseAgain := by
  apply ce_iff.mpr
  apply project (q := fun i s => ∃ t u, s ≤ t ∧ t ≤ u ∧
    occupied s i ∧ ¬ occupied t i ∧ occupied u i)
  apply project (q := fun (z : Nat × Nat) t => ∃ u, z.2 ≤ t ∧ t ≤ u ∧
    occupied z.2 z.1 ∧ ¬ occupied t z.1 ∧ occupied u z.1)
  apply project (q := fun (z : (Nat × Nat) × Nat) u => z.1.2 ≤ z.2 ∧ z.2 ≤ u ∧
    occupied z.1.2 z.1.1 ∧ ¬ occupied z.2 z.1.1 ∧ occupied u z.1.1)
  have i := (P.self (α := ((Nat × Nat) × Nat) × Nat)).fst.fst.fst
  have s := (P.self (α := ((Nat × Nat) × Nat) × Nat)).fst.fst.snd
  have t := (P.self (α := ((Nat × Nat) × Nat) × Nat)).fst.snd
  exact (leCheck s t).semi.and ((leCheck t P.self.snd).semi.and
    ((occupiedCost s i).and ((vacantCost t i).and (occupiedCost P.self.snd i))))

def Three (B F : Pred) := ∃ A D R, CE B A ∧ CE B D ∧ CE B R ∧
  (∀ i, R i → D i) ∧ (∀ i, D i → A i) ∧ ∀ i, F i ↔ (A i ∧ ¬ D i) ∨ R i

theorem domainThree : Three second (dom table) := by
  refine ⟨rose,fell,roseAgain,roseCost,fellCost,againCost,?_,?_,three⟩
  · rintro i ⟨s,t,_,m,_,x,y,_⟩
    exact ⟨s,t,m,x,y⟩
  · rintro i ⟨s,_,_,x,_⟩
    exact ⟨s,x⟩

theorem threeFrom (d : Difference B F) : Three B F := by
  obtain ⟨A,D,a,b,e⟩ := d
  have v : CE B zero := ce_iff.mpr ((basic (P.const false)).congr (by simp [zero]))
  have c : CE B (fun i => A i ∧ D i) := ce_iff.mpr ((ce_iff.mp a).and (ce_iff.mp b))
  refine ⟨_,_,_,a,c,v,fun _ h => h.elim,fun _ h => h.1,?_⟩
  intro i
  simp only [e,zero]
  grind

theorem threeJoin (a : Three B F) (b : Three B G) : Three B (plus F G) := by
  obtain ⟨_,_,_,x,y,z,r,t,f⟩ := a
  obtain ⟨_,_,_,x',y',z',r',t',g⟩ := b
  refine ⟨_,_,_,x.combine x',y.combine y',z.combine z',?_,?_,?_⟩
  · intro i; by_cases q : L i = 0 <;> simp only [plus,q,ite_true,ite_false] <;> first | apply r | apply r'
  · intro i; by_cases q : L i = 0 <;> simp only [plus,q,ite_true,ite_false] <;> first | apply t | apply t'
  · intro i; by_cases q : L i = 0 <;> simp [plus,q,f,g]

theorem exampleThree : Three second exampleSet :=
  threeJoin (threeFrom (Tagged.easy (jumpStrict first).1.1))
    (threeJoin domainThree (threeFrom tableCost))

theorem upper (h : Three B F) : Reduces F (jump B) := by
  obtain ⟨A,D,R,a,d,r,_,_,e⟩ := h
  have x := a.leJump
  have y := d.leJump
  have z := r.leJump
  constructor
  · apply ce_iff.mpr
    exact (((ce_iff.mp x.1).and (ce_iff.mp y.2)).or (ce_iff.mp z.1)).congr
      (fun i => (e i).symm)
  · apply ce_iff.mpr
    apply (((ce_iff.mp x.2).or (ce_iff.mp y.1)).and (ce_iff.mp z.2)).congr
    intro i
    simp only [neg,e]
    grind

theorem location : Strict first exampleSet ∧ Strict exampleSet third := by
  have b : Reduces first second := (jumpStrict first).1
  have h : Reduces second third := (jumpStrict second).1
  exact ⟨⟨projects.1,fun a => incomparable.1 (a.trans b)⟩,
    upper exampleThree,fun a => incomparable.2 (h.trans a)⟩

end TLCA18.Witness
