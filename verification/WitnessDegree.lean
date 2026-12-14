import WitnessGrowth
import WitnessRun
import UniqueChoice
import MixedProjection
import TaggedData

/-! The constructed table is itself a difference over B. Its exact
degree representative contains the domain as a separate summand. -/
namespace TLCA18.Witness
open Index Oracle Divergent

variable {α : Type} [Enc α] {t z : α → Nat} {B F T G V : Pred}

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

def zeroGraph (F : Pred) : Pred := fun z => R z = 0 ∧ F (L z)

theorem zeroCost (h : CE B F) : CE B (zeroGraph F) :=
  ce_iff.mpr ((isEq P.self.rightN (P.const 0)).semi.and ((ce_iff.mp h).comp P.self.leftN))

theorem zeroDifference (d : Difference B F) : Difference B (zeroGraph F) := by
  obtain ⟨A,D,a,b,v⟩ := d
  refine ⟨_,_,zeroCost a,zeroCost b,fun z => ?_⟩
  simp only [zeroGraph,v]
  grind

theorem zeroDecision (a : Reduces F B) : Reduces (zeroGraph F) B := by
  refine ⟨zeroCost a.1,ce_iff.mpr ?_⟩
  apply ((isEq P.self.rightN (P.const 0)).neg.semi.or
    ((ce_iff.mp a.2).comp P.self.leftN)).congr
  intro z
  simp only [neg,zeroGraph]
  grind

theorem zeroDomain (F) : dom (zeroGraph F) = F := by
  funext i
  simp [dom,zeroGraph]

theorem zeroFinite (F) : FiniteRows (zeroGraph F) :=
  fun i => ⟨1,fun j h => by simp [zeroGraph] at h; omega⟩

theorem uniqueFinite (s : ∀ i j k, V (pair i j) → V (pair i k) → j = k) : FiniteRows V := by
  intro i
  by_cases h : dom V i
  · obtain ⟨j,a⟩ := h
    exact ⟨j+1,fun k b => by rw [s _ _ _ b a]; omega⟩
  · exact ⟨0,fun j a => (h ⟨j,a⟩).elim⟩

def tagged (U V : Pred) : Pred := fun z =>
  plus U V (pair (L (L z)) (pair (R (L z)) (R z)))

theorem tagP : P (fun z => pair (L (L z)) (pair (R (L z)) (R z))) :=
  P.self.leftN.leftN.pairing (P.self.leftN.rightN.pairing P.self.rightN)

theorem tagCost (h : CE B F) (g : CE B G) : CE B (tagged F G) :=
  ce_iff.mpr ((ce_iff.mp (h.combine g)).comp tagP)

theorem tagDifference (h : Difference B F) (g : Difference B G) : Difference B (tagged F G) := by
  obtain ⟨A,D,a,b,v⟩ := h
  obtain ⟨C,E,c,d,u⟩ := g
  refine ⟨_,_,tagCost a c,tagCost b d,fun z => ?_⟩
  by_cases k : L (L z) = 0 <;> simp [tagged,plus,k,v,u]

theorem tagDecision (a : Reduces F B) (b : Reduces G B) : Reduces (tagged F G) B :=
  (a.combine b).pre tagP (fun _ => Iff.rfl)

theorem tagDomain (F G) : dom (tagged F G) = plus (dom F) (dom G) := by
  funext i
  by_cases e : L i = 0 <;> simp [tagged,plus,dom,e]

theorem tableProjection (d : Difference second T) : Mixed.PureProjection (bundle T) := by
  have k : Reduces first (bundle T) := leftJoin _ _
  have l : Reduces T (bundle T) := (rightJoin _ _).trans (rightJoin _ _)
  refine ⟨k,_,tagDifference (zeroDifference (Tagged.easy (jumpStrict first).1.1))
    (tagDifference d (zeroDifference d)),tagDecision (zeroDecision k)
      (tagDecision l (zeroDecision l)),?_⟩
  change ∀ i, bundle T i ↔ dom _ i
  rw [tagDomain,tagDomain,zeroDomain,zeroDomain]
  exact fun _ => Iff.rfl

def exampleSet := bundle table

theorem projects : Mixed.PureProjection exampleSet := tableProjection tableCost

theorem noEquivalent (a : Reduces exampleSet G) (b : Reduces G exampleSet)
    (d : Difference second V) (g : Reduces V G)
    (p : ∀ i, G i ↔ ∃ j, V (pair i j)) : ¬ FiniteRows V := by
  have eq : G = dom V := funext fun i => propext (p i)
  subst G
  have u : Reduces (dom table) exampleSet := (leftJoin _ _).trans (rightJoin _ _)
  exact noFinite d (g.trans b) b.2 (u.trans a).2

theorem noDifference (a : Reduces exampleSet G) (b : Reduces G exampleSet) :
    ¬ Difference second G := by
  intro d
  exact noEquivalent a b (zeroDifference d) (zeroDecision (Reduces.refl G))
    (by simp [zeroGraph]) (zeroFinite _)

theorem incomparable : ¬ Reduces exampleSet second ∧ ¬ Reduces second exampleSet := by
  constructor
  · intro h
    exact noDifference (Reduces.refl _) (Reduces.refl _) (Tagged.easy h.1)
  · intro b
    obtain ⟨V,d,g,_,p,q⟩ := (UniqueRows.singleIff b).mp projects.forget
    exact noEquivalent (Reduces.refl _) (Reduces.refl _) d g p (uniqueFinite q)

end TLCA18.Witness
