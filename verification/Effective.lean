import Representation
import Recognition
import SearchProgram

/-! The two directions of the criterion preserve decidability in a
concrete programming model. Inputs can be codes of open terms. -/
namespace TLCA18.Effective
open Interaction T Realizer Basis Representation Obstructions

theorem neg : Real Bool.not := by
  have e : Bool.not = fun b => Realizer.select b false true := by funext b; cases b <;> rfl
  rw [e]
  assemble [Real.select,Real.no,Real.yes]

theorem allList {α : Type} [Model α] : Real (@List.all α) := by
  have e : @List.all α = fun l f => foldL l (fun a r => f a && r) true := by
    funext l f
    induction l <;> simp_all [foldL]
  rw [e]
  assemble [Real.foldL,Real.and,Real.yes]

theorem predecessor : Real Nat.pred := by
  have e : Nat.pred = fun n => primitive n (fun i _ => i) 0 := by
    funext n
    rw [unfoldPrimitive]
    cases n <;> rfl
  rw [e]
  assemble [Real.primitive,Real.num 0]

theorem minus : Real (fun a b : Nat => a-b) := by
  have e : (fun a b : Nat => a-b) = fun a b => foldN b Nat.pred a := by
    funext a b
    induction b with
    | zero => rfl
    | succ b h =>
      change a-(b+1) = Nat.pred (foldN b Nat.pred a)
      rw [← h,Nat.pred_eq_sub_one]
      omega
  rw [e]
  assemble [Real.fold,predecessor]

theorem maximum : Real (fun a b : Nat => max a b) := by
  have e : (fun a b : Nat => max a b) = fun a b => a+(b-a) := by funext a b; omega
  rw [e]
  assemble [Real.plus,minus]

theorem size : Real rank := by
  apply Real.recTree rank (fun n => n+1) (fun n => n+1) (fun a b => max a b+1)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  all_goals assemble [maximum,Real.plus,Real.num 1]

theorem subsets : Real choices := by
  have e : choices = fun l => foldL l (fun a c => c ++ c.map (a :: ·)) [[]] := by
    funext l
    induction l <;> simp_all [choices,foldL]
  rw [e]
  assemble [Real.append,Real.map,Real.cons,Real.nil,Real.foldL]

def member (p : T) (l : List T) := decide (p ∈ l)
theorem testMem : Real member := Real.mem Real.termEq

theorem closedTest : Real invariant := by
  change Real (fun (l : List T) (allow : T → Bool) =>
    l.all fun p => (Upper.next p).all fun q => !allow q || member q l)
  assemble [allList,Real.next,neg,Real.or,testMem]

theorem reach : Real via := by
  have e : via = fun u p q => member p u && (choices u).all fun l =>
      !(member p l && invariant l (fun a => member a u)) || member q l := by
    funext u p q
    unfold via member
    congr 1
    apply congrArg (List.all _)
    funext l
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Bool.or_eq_true,Bool.not_eq_true',Bool.and_eq_false_iff]
    by_cases h : p ∈ l <;> simp [h]
    cases invariant l (fun a => decide (a ∈ u)) <;> simp
  rw [e]
  assemble [Real.and,Real.or,neg,allList,testMem,subsets,closedTest]

theorem enumerate : Real (fun x => (present x).stage) := by
  change Real (fun (x : T → Bool) (p : T) i =>
    (Diagonal.terms i).any (fun q => via (Diagonal.terms i) p q && x q))
  assemble [Real.pool,Real.any,reach,Real.and]

theorem finiteGraph : Real (fun x => (present x).finite) := by
  change Real (fun (x : T → Bool) (p : T) (l : List T) => l.any (fun q => via l p q && x q))
  assemble [Real.any,reach,Real.and]

def chooseAt (stage : T → Nat → Bool) (small : T → List T → Bool)
    (t : T) (n : Nat) (u : List T) :=
  (u.any fun p => via u p t && (List.range (n+1)).any (stage p)) ||
    (choices u).any fun l => member t l && invariant l (fun _ => true) && small t l

set_option maxHeartbeats 600000 in
theorem choicesTest : Real chooseAt := by
  unfold chooseAt
  assemble [Real.any,reach,Real.and,Real.or,Real.range,Real.plus,Real.num 1,
    subsets,testMem,closedTest,Real.yes]

theorem build : Real (fun s d => accept ⟨s,d⟩) := by
  change Real (fun s d (t : T) => chooseAt s d t (rank t) (Diagonal.terms (rank t)))
  assemble [choicesTest,size,Real.pool]

def ByProgram (E : Theory) :=
  ∃ x : T → Bool, Real x ∧ Represents E (pred x)

def ByData (E : Theory) :=
  ∃ (Y : T → Prop) (b : Programs), Real b.stage ∧ Real b.finite ∧ Data E Y b

theorem criterion {E : Theory} (c : Congruence E) (beta : Includes BEqv E) :
    ByProgram E ↔ ByData E := by
  constructor
  · rintro ⟨x,h,r⟩
    exact ⟨_,present x,enumerate.ap h,finiteGraph.ap h,extract c x r⟩
  · rintro ⟨Y,b,s,d,g⟩
    exact ⟨accept b,(build.ap s).ap d,realize c beta g⟩

def leftTest : T → T → Bool
  | .app p a, b => equals p (.var 0) && equals a b
  | _, _ => false

theorem left : Real leftTest := by
  apply Real.below leftTest (fun _ _ => false) (fun _ _ _ => false)
    (fun p a _ _ b => equals p (.var 0) && equals a b)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  all_goals assemble [Real.termEq,Real.varCode,Real.num 0,Real.and,Real.no]

theorem comparison : Real Recognition.check := by
  apply Real.below Recognition.check (fun _ => false) (fun _ _ => false)
    (fun p q _ _ => leftTest p q) (fun _ => rfl) (fun _ => rfl)
  · intro p q
    cases p with
    | app p a =>
      cases p with
      | var i => cases i <;> simp [Recognition.check,leftTest,equals]
      | _ => simp [Recognition.check,leftTest,equals]
    | _ => rfl
  all_goals assemble [Real.no,left]

theorem positive : ByProgram BEqv ∧ ByData BEqv := by
  have h : ByProgram BEqv := ⟨_,comparison,fun _ _ => (Recognition.oneComparison _ _).symm⟩
  exact ⟨h,(criterion betaCongruence (fun h => h)).mp h⟩

theorem forbidden {E : Theory} (c : Congruence E) (beta : Includes BEqv E)
    (etaEq : E loop (eta loop)) : ¬ ByData E := by
  intro h
  obtain ⟨_,_,r⟩ := (criterion c beta).mpr h
  exact noEta etaEq r

end TLCA18.Effective
