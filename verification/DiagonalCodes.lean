import BetaCodes
import UnboundedSearch

/-! Primitive recursive construction of the finite tables from C011.
A single fixed t is stored as syntax. No interpreter runs t here. -/
namespace TLCA18.Index
open Interaction T Diagonal
variable {α : Type} [Enc α]

theorem poolP : P terms := by
  have u : P (fun z : Nat × Nat => terms z.2) := by
    apply P.iter (u := fun _ : Nat => terms)
      (s := fun _ n l => .var n :: (l ++ l.map T.lam ++
        l.flatMap fun p => l.map (p ⬝ ·))) (P.const []) _ (fun _ _ => rfl)
    numeric []
  exact u.comp ((P.const 0).mk P.self)

theorem P.pool {n : α → Nat} (h : P n) : P (fun x => terms (n x)) := poolP.comp h

theorem pairsP : P pairs := by
  unfold pairs; numeric [P.pool]

theorem P.equations {n : α → Nat} (h : P n) : P (fun x => pairs (n x)) := pairsP.comp h

theorem listsP : P lists := by
  have u : P (fun z : Nat × Nat => lists z.2) := by
    apply P.iter (u := fun _ : Nat => lists)
      (s := fun _ n l => l ++ (pairs n).flatMap fun e => l.map (e :: ·))
      (P.const [[]]) _ (fun _ _ => rfl)
    numeric [P.equations]
  exact u.comp (P.self.mk P.self)

theorem P.lists {n : α → Nat} (h : P n) : P (fun x => Diagonal.lists (n x)) := listsP.comp h

theorem P.pairCode {a b : α → Nat} (h : P a) (k : P b) :
    P (fun x => Coding.pair (a x) (b x)) :=
  ((h.plus k).times (h.plus k)).plus h

theorem numberP : P Coding.number := by
  apply P.simple _ (fun i => 3*i) (fun _ n => 3*n+1)
    (fun _ _ m n => 3*Coding.pair m n + 2) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  all_goals numeric [P.pairCode]

theorem P.number {a : α → T} (h : P a) : P (fun x => Coding.number (a x)) := numberP.comp h

theorem packP : P Coding.pack := by
  let c := fun (e : Eqn) y => Coding.pair
    (Coding.pair (Coding.number e.1) (Coding.number e.2)) y + 1
  have e : Coding.pack = fun l => l.foldr c 0 := by
    funext l
    induction l with
    | nil => rfl
    | cons a l ih => cases a; rw [Coding.pack,List.foldr_cons,ih]
  rw [e]
  apply P.foldList (f := fun _ => c) P.self (P.const 0)
  unfold c; numeric [P.pairCode,P.number]

theorem quotedP (t : T) : P (Coding.quoteData t) := by
  have u : P (fun z : Nat × Nat => Coding.iter z.2) := by
    apply P.iter (u := fun _ : Nat => Coding.iter)
      (s := fun _ _ p => T.var 1 ⬝ p) (P.const _) _ (fun _ _ => rfl)
    numeric []
  exact (u.comp ((P.const 0).mk ((P.const (Coding.number t)).pairCode packP))).lam.lam

theorem P.generator (t : T) {l : α → Blocks} (h : P l) :
    P (fun x => run Coding.quoteData t (l x)) :=
  (P.const t).app ((quotedP t).comp h)

theorem P.inList {a : α → Eqn} {l : α → Blocks} (k : P a) (h : P l) :
    P (fun x => Realizer.contains (a x) (l x)) := k.mem h

theorem transitiveP : P Realizer.transitive := by
  have e : Realizer.transitive = fun h => h.flatMap fun a =>
      (h.filter fun b => decide (a.2 = b.1)).map fun b => (a.1,b.2) := by
    funext h
    have q (a b : T) : (a == b) = decide (a=b) := by apply Bool.eq_iff_iff.mpr; simp
    simp only [Realizer.transitive,q]
  rw [e]; numeric []

theorem P.transPairs {a : α → Blocks} (k : P a) :
    P (fun x => Realizer.transitive (a x)) := transitiveP.comp k

theorem seedsP (t : T) :
    P (fun z : Eqn × Nat => Realizer.axiomsFor (run Coding.quoteData t) z.1 z.2) := by
  unfold Realizer.axiomsFor
  apply P.map
  · numeric [P.inList,P.lists]
  · exact (P.const _).mk ((P.const loop).app (P.generator t P.self.snd))

theorem P.seeds (t : T) {a : α → Eqn} {n : α → Nat} (k : P a) (b : P n) :
    P (fun x => Realizer.axiomsFor (run Coding.quoteData t) (a x) (n x)) :=
  (seedsP t).comp (k.mk b)

set_option maxHeartbeats 1400000 in
theorem rulesP (t : T) : P (fun z : Eqn × Nat × Blocks =>
    Realizer.rules (run Coding.quoteData t) z.1 z.2.1 z.2.2) := by
  unfold Realizer.rules Realizer.select
  numeric [P.inList,P.transPairs,P.pool,P.next,P.seeds t,P.equations]

theorem factsP (t : T) : P (fun z : Eqn × Nat => facts (run Coding.quoteData t) z.1 z.2) := by
  apply P.iter (u := facts (run Coding.quoteData t))
    (s := Realizer.rules (run Coding.quoteData t)) (P.const []) (rulesP t)
  intro e n
  simp only [facts,Realizer.rules,Realizer.select,Realizer.contains,decide_eq_true_eq]
  rfl

theorem P.factsN (t : T) {e : α → Eqn} {n : α → Nat} (a : P e) (b : P n) :
    P (fun x => facts (run Coding.quoteData t) (e x) (n x)) := (factsP t).comp (a.mk b)

theorem outP (t : T) : P (fun z : Nat × T × T × Nat =>
    out (run Coding.quoteData t) z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold out
  numeric [P.equations,P.factsN t]

end TLCA18.Index
