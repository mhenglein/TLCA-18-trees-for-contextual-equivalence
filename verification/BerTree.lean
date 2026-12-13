import Kleene

/-! Finite positive labels of Berarducci trees. Invalid paths have no
labels. A valid position with no label is bottom. -/
namespace TLCA18.Ber
open Interaction T

inductive Seen : T → List Nat → Nat → Prop where
  | var {p i} (r : Red p (.var i)) : Seen p [] (i+2)
  | lam {p b} (r : Red p (.lam b)) : Seen p [] 0
  | app {p u v} (r : Red p (u ⬝ v)) (no : ¬ CanLam u) : Seen p [] 1
  | body {p b w a} (r : Red p (.lam b)) (s : Seen b w a) : Seen p (0::w) a
  | left {p u v w a} (r : Red p (u ⬝ v)) (no : ¬ CanLam u)
      (s : Seen u w a) : Seen p (0::w) a
  | right {p u v w a} (r : Red p (u ⬝ v)) (no : ¬ CanLam u)
      (s : Seen v w a) : Seen p (1::w) a

def Same (p q : T) := ∀ w a, Seen p w a ↔ Seen q w a

end TLCA18.Ber
