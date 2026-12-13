import UniqueChoice

/-! Above the second jump, the projected difference condition is
exactly two successive steps of relative enumeration. -/
namespace TLCA18.UniqueRows
open Index Oracle Divergent

variable {B G F : Pred}

/-- Each successive set computes the preceding oracle and is
computably enumerable relative to it. Either step may be trivial. -/
def TwoSteps (B F : Pred) :=
  ∃ G, Reduces B G ∧ CE B G ∧ Reduces G F ∧ CE G F

theorem twoSteps (d : Reduces B F) (r : Rows B F) : TwoSteps B F := by
  obtain ⟨D,a,c,g⟩ := r
  refine ⟨plus B D, leftJoin B D, (Reduces.refl B).1.combine a,
    d.combine c, ce_iff.mpr ?_⟩
  have test := ce_iff.mp (rightJoin B D).2
  exact (project (q := fun i j => ¬ D (pair i j))
    (test.comp (P.self.fst.pairing P.self.snd))).congr fun i => (g i).symm

/-- A proposed transcript z encodes an input and the entire guessed
prefix. Malformed answers other than 0 and 1 fail the positive test. -/
def word (z : Nat) : List Nat := read (R z)

theorem wordP : P word := P.self.rightN.decode

def positives (G : Pred) (l : List Nat) :=
  ∀ i, i < l.length → lookup l i = 0 ∨ (G i ∧ lookup l i = 1)

def conflict (G : Pred) (l : List Nat) :=
  ∃ i, i < l.length ∧ G i ∧ lookup l i = 0

theorem split (G : Pred) (l : List Nat) :
    positives G l ∧ ¬ conflict G l ↔ l = prefixOf G l.length := by
  rw [← correct]
  unfold positives conflict
  constructor
  · rintro ⟨a,b⟩ i h
    rcases a i h with p|p
    · exact .inr ⟨fun k => b ⟨i,h,k,p⟩,p⟩
    · exact .inl p
  · intro h
    constructor
    · intro i d
      exact (h i d).elim Or.inr fun e => .inl e.2
    · rintro ⟨i,d,a,b⟩
      rcases h i d with p|p
      · exact Nat.zero_ne_one (b.symm.trans p.2)
      · exact p.1 a

theorem positivesCost (g : CE B G) : Semi B (positives G) := by
  let r := fun z : List Nat × Nat => lookup z.1 z.2
  have k : P r := lookupP P.self.fst P.self.snd
  apply bounded (q := fun l i => lookup l i = 0 ∨ (G i ∧ lookup l i = 1)) (lengthP P.self)
  exact ((basic (k.test (P.const 0))).or
    (((ce_iff.mp g).comp P.self.snd).and (basic (k.test (P.const 1))))).congr
      (fun _ => by simp [r])

theorem conflictCost (g : CE B G) : Semi B (conflict G) := by
  have less : Semi B (fun z : List Nat × Nat => z.2 < z.1.length) := by
    apply (basic (((lengthP P.self.fst).minus P.self.snd).test (P.const 0)).neg).congr
    intro z
    simp [Nat.sub_eq_zero_iff_le]
  apply project (q := fun l i => i < l.length ∧ G i ∧ lookup l i = 0)
  exact less.and (((ce_iff.mp g).comp P.self.snd).and
    ((basic ((lookupP P.self.fst P.self.snd).test (P.const 0))).congr
      (fun _ => by simp)))

noncomputable def run (G : Pred) (f : Test Nat) (z : Nat) :=
  f (L z,word z) = true ∧ word z = prefixOf G (word z).length

theorem runCost (G : Pred) {f : Test Nat} (p : P f) : Reduces (run G f) G := by
  let u : Test Nat := fun v =>
    f (L v.1,word v.1) && decide (word v.1 = v.2)
  have q : P u := (p.comp (P.self.fst.leftN.mk (wordP.comp P.self.fst))).conj
    ((wordP.comp P.self.fst).test P.self.snd)
  exact (stageDecision q G).pre (P.self.pairing (lengthP wordP))
    (fun z => by simp [atStage,u,run])

theorem ofTwoSteps (h : TwoSteps second F) : Projects F := by
  obtain ⟨G,b,g,d,e⟩ := h
  obtain ⟨f,p,a,c⟩ := ce_iff.mp e
  have empty : CE second (fun _ => False) :=
    ce_iff.mpr ((basic (P.const false)).congr fun _ => by simp)
  have pos := (basic (p.comp (P.self.leftN.mk wordP))).and ((positivesCost g).comp wordP)
  have bad := (conflictCost g).comp wordP
  refine ⟨((jumpStrict first).1.trans b).trans d,_,run G f,_,_,empty,
    (runCost G p).trans d,ce_iff.mpr pos,ce_iff.mpr bad,?_,?_⟩
  · intro z
    simp only [run, and_assoc, split]
  · intro i
    simp only [false_or,run,word,left,right]
    constructor
    · intro r
      obtain ⟨k,t⟩ := c i r
      exact ⟨code (prefixOf G k),by simp [t k (Nat.le_refl k)]⟩
    · rintro ⟨j,r,w⟩
      rw [w] at r
      exact a i _ r

theorem twoStepsIff (d : Reduces second F) : Projects F ↔ TwoSteps second F :=
  ⟨fun h => twoSteps d (rows h d),ofTwoSteps⟩

end TLCA18.UniqueRows
