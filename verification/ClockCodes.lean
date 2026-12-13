import Bounds

/-! The uniform totality test from C011 also has primitive recursive
membership when the stage matrix is primitive recursive. -/
namespace TLCA18.Index
open Interaction T Classification

def rowPR (f : Nat → Complexity.Matrix) := P (fun z : Three => f z.1 z.2.1 z.2.2)

theorem numeralP : P Labels.numeral := by
  have h : P (fun z : Nat × Nat => Labels.numeral z.2) := by
    apply P.iter (u := fun _ : Nat => Labels.numeral) (s := fun _ _ => T.lam)
      (P.const ident) _ (fun _ _ => rfl)
    numeric []
  exact h.comp (P.self.mk P.self)

variable {α : Type} [Enc α] {F : Nat → Complexity.Matrix}
theorem P.numeral {n : α → Nat} (h : P n) : P (fun x => Labels.numeral (n x)) :=
  numeralP.comp h
theorem P.indexN {p : α → T} (h : P p) : P (fun x => Labels.index (p x)) := h.nodes.minus (P.const _)

theorem rowPR.readAt (h : rowPR F) {e n i : α → Nat} (u : P e) (v : P n) (w : P i) :
    P (fun x => F (e x) (n x) (i x)) := P.comp h (u.mk (v.mk w))

theorem rowPR.allowedAt (h : rowPR F) {e n i : α → Nat} (u : P e) (v : P n) (w : P i) :
    P (fun x => Complexity.allowed (F (e x)) (n x) (i x)) := by
  unfold Complexity.allowed
  refine (w.test (P.const 0)).disj ?_
  apply P.any (w.plus (P.const 1)).range
  exact h.readAt (u.comp P.self.fst) (v.comp P.self.fst) P.self.snd

def fieldTest (f : Complexity.Matrix) (a b : T) :=
  (decide (width b = 0) && decide (a = b)) ||
    (decide (a = Labels.numeral (Labels.index a)) &&
     decide (b = Complexity.clock (Complexity.ticks b)) &&
     Complexity.allowed f (Labels.index a) (Complexity.ticks b))

theorem rowPR.fieldAt (h : rowPR F) {e : α → Nat} {a b : α → T}
    (r : P e) (s : P a) (t : P b) :
    P (fun x => fieldTest (F (e x)) (a x) (b x)) := by
  unfold fieldTest
  exact ((t.widthN.test (P.const 0)).conj (s.test t)).disj
    (((s.test s.indexN.numeral).conj (t.test t.ticksN.clockN)).conj (h.allowedAt r s.indexN t.ticksN))

def clockTest (f : Complexity.Matrix) (p : T) :=
  splitT p (fun _ => false) (fun q =>
    splitT q (fun _ => false) (fun _ => false) fun t b =>
    splitT t (fun _ => false) (fun _ => false) fun w a =>
    decide (w = .var 0) && fieldTest f a b) (fun _ _ => false)

theorem clock_eq (f : Complexity.Matrix) (p : T) :
    Complexity.test f p = clockTest f p := by
  cases p with
  | lam p =>
    cases p with
    | app q b =>
      cases q with
      | app w a =>
        cases w with
        | var i =>
          cases i with
          | zero =>
            simp [Complexity.test,Universal.accepts,Complexity.extra,clockTest,splitT,fieldTest]
          | succ => rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem clockTestP (h : rowPR F) :
    P (fun z : Nat × T => Complexity.test (F z.1) z.2) := by
  simp only [clock_eq,clockTest]
  numeric [h.fieldAt]

end TLCA18.Index
