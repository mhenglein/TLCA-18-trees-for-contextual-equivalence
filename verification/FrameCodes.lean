import DiagonalCodes

namespace TLCA18.Index
open Interaction T Diagonal Levels Complexity

variable {α : Type} [Enc α]

theorem clockP : P clock := by
  have h : P (fun p : Nat × Nat => clock p.2) := by
    apply P.iter (u := fun _ : Nat => clock) (s := fun _ _ => T.lam)
      (P.const beast) _ (fun _ _ => rfl)
    numeric []
  exact h.comp (P.self.mk P.self)

theorem P.clockN {i : α → Nat} (h : P i) : P (fun x => clock (i x)) := clockP.comp h
theorem P.ticksN {i : α → T} (h : P i) : P (fun x => ticks (i x)) :=
  h.nodes.minus (P.const _)

abbrev Four := Nat × Nat × Nat × Nat

def MatrixPR (F : Nat → Input) := P (fun z : Four => F z.1 z.2.1 z.2.2.1 z.2.2.2)

variable {F : Nat → Input}

theorem MatrixPR.applyAt (h : MatrixPR F)
    {n i j k : α → Nat} (a : P n) (b : P i) (c : P j) (d : P k) :
    P (fun x => F (n x) (i x) (j x) (k x)) := P.comp h (a.mk (b.mk (c.mk d)))

theorem badP (h : MatrixPR F) :
    P (fun z : Four => bad (F z.1) z.2.1 z.2.2.1 z.2.2.2) := by
  unfold bad
  numeric [h.applyAt]

theorem MatrixPR.badAt (h : MatrixPR F)
    {n i j k : α → Nat} (a : P n) (b : P i) (c : P j) (d : P k) :
    P (fun x => bad (F (n x)) (i x) (j x) (k x)) := (badP h).comp (a.mk (b.mk (c.mk d)))

theorem P.atLevel (t : T) {i k : α → Nat} {p q : α → T}
    (a : P i) (b : P p) (c : P q) (d : P k) :
    P (fun x => out (run Coding.quoteData t) (i x) (p x) (q x) (k x)) :=
  (outP t).comp (a.mk (b.mk (c.mk d)))

def inspect (t : T) (f : Input) (i j : Nat) (c p q : T) :=
  decide (c = clock (ticks c)) && (List.range (ticks c + 1)).any
    (fun l => out (run Coding.quoteData t) i p q l || bad f i j l)

theorem MatrixPR.inspectAt (h : MatrixPR F) (t : T)
    {n i j : α → Nat} {c p q : α → T}
    (u : P n) (v : P i) (w : P j) (r : P c) (s : P p) (b : P q) :
    P (fun x => inspect t (F (n x)) (i x) (j x) (c x) (p x) (q x)) := by
  unfold inspect
  apply P.conj (r.test r.ticksN.clockN)
  apply P.any (r.ticksN.plus (P.const 1)).range
  exact (P.atLevel t (v.comp P.self.fst) (s.comp P.self.fst) (b.comp P.self.fst) P.self.snd).disj
    (h.badAt (u.comp P.self.fst) (v.comp P.self.fst) (w.comp P.self.fst) P.self.snd)

def frameTest (t : T) (f : Input) (z : T) :=
  splitT z (fun _ => false) (fun _ => false) fun z q =>
  splitT z (fun _ => false) (fun _ => false) fun z p =>
  splitT z (fun _ => false) (fun _ => false) fun z c =>
  splitT z (fun _ => false) (fun _ => false) fun a b =>
  splitT a (fun i =>
    splitT b (fun j => inspect t f i j c p q) (fun _ => false) (fun _ _ => false))
    (fun _ => false) (fun _ _ => false)

theorem frame_eq (t : T) (f : Input) (z : T) :
    membership Coding.quoteData t f z = frameTest t f z := by
  cases z with
  | app u _ =>
    cases u with
    | app u _ =>
      cases u with
      | app u _ =>
        cases u with
        | app a b => cases a <;> cases b <;> rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

set_option maxHeartbeats 1200000 in
theorem membershipP (t : T) (h : MatrixPR F) :
    P (fun z : Nat × T => membership Coding.quoteData t (F z.1) z.2) := by
  simp only [frame_eq,frameTest]
  numeric [h.inspectAt t]

end TLCA18.Index
