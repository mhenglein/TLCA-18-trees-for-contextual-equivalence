import DegreeResult

/-! Oracle computations by finite transcripts. A test sees only the
first k answers and a natural-number witness. No bound on k is imposed.
Both acceptance and rejection must be enumerable for a decision. -/
namespace TLCA18.Oracle
open Index

abbrev Pred := Nat → Prop

def plus (B A : Pred) : Pred := fun n => if L n = 0 then B (R n) else A (R n)

noncomputable def prefixOf (B : Pred) (k : Nat) : List Nat :=
  (List.range k).map fun i => code (Degree.bit (B i))

def CE (B S : Pred) :=
  ∃ f : Nat × List Nat × Nat → Bool, P f ∧
    ∀ x, S x ↔ ∃ k t, f (x,prefixOf B k,t) = true

def accept (B : Pred) (e x : Nat) :=
  ∃ k t, sim e (pair x (code (prefixOf B k))) t = 2

def neg (A : Pred) : Pred := fun n => ¬ A n

def Reduces (A B : Pred) := CE B A ∧ CE B (neg A)

def Strict (A B : Pred) := Reduces A B ∧ ¬ Reduces B A

def jump (A : Pred) : Pred := fun n => accept A (L n) (R n)

def zero : Pred := fun _ => False

def second := jump (jump zero)
def third := jump second

end TLCA18.Oracle
