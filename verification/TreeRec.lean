import TermCodes

namespace TLCA18.Index
open Interaction T

/-- Compose proved closure rules. Each subgoal has one explicit input,
possibly a nested product. No evaluation or reflection is used. -/
macro "numeric" "[" ts:term,* "]" : tactic =>
  `(tactic| repeat' first
    | assumption
    | exact P.self
    | apply P.const
    | with_reducible first
      | apply P.fst
      | apply P.snd
      | apply P.mk
      | apply P.var
      | apply P.lam
      | apply P.app
      | apply P.plus
      | apply P.minus
      | apply P.times
      | apply P.maxN
      | apply P.conj
      | apply P.disj
      | apply P.neg
      | apply P.test
      | apply P.select
      | apply P.encode
      | apply P.decode
      | apply P.pairing
      | apply P.leftN
      | apply P.rightN
      | apply P.prevN
      | apply P.cons
      | apply P.append
      | apply P.range
      | apply P.mem
      | apply P.map
      | apply P.filter
      | apply P.flatMap
      | apply P.any
      | apply P.all
      | apply P.casesT
      $[| apply $ts]*)

variable {α β : Type} [Enc α] [Enc β] [Full β]

/-- A depth-aware tree traversal. Crossing a binder increases the depth,
but decreases the code of (term, depth), by the choice of pairing. -/
theorem P.tree (f : α → T → Nat → β) (v : α → Nat → Nat → β)
    (l : α → Nat → T → β → β) (a : α → Nat → T → T → β → β → β)
    (xv : ∀ x i d, f x (.var i) d = v x d i)
    (xl : ∀ x p d, f x (.lam p) d = l x d p (f x p (d+1)))
    (xa : ∀ x p q d, f x (p ⬝ q) d = a x d p q (f x p d) (f x q d))
    (hv : P (fun z : α × Nat × Nat => v z.1 z.2.1 z.2.2))
    (hl : P (fun z : α × Nat × T × β => l z.1 z.2.1 z.2.2.1 z.2.2.2))
    (ha : P (fun z : α × Nat × T × T × β × β =>
      a z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)) :
    P (fun z : α × T × Nat => f z.1 z.2.1 z.2.2) := by
  let s := fun (x : α) (z : T × Nat) (db : Nat) =>
    splitT z.1 (v x z.2)
      (fun p => l x z.2 p (prev z db (p,z.2+1)))
      (fun p q => a x z.2 p q (prev z db (p,z.2)) (prev z db (q,z.2)))
  apply P.course (fun x z => f x z.1 z.2) s
  · unfold s
    apply P.casesT
    · numeric []
    · exact hv.comp (P.self.fst.fst.mk (P.self.fst.snd.fst.snd.mk P.self.snd))
    · exact hl.comp (P.self.fst.fst.mk (P.self.fst.snd.fst.snd.mk (P.self.snd.mk
        (P.self.fst.snd.fst.prevN P.self.fst.snd.snd
          (P.self.snd.mk (P.self.fst.snd.fst.snd.plus (P.const 1)))))))
    · exact ha.comp (P.self.fst.fst.mk (P.self.fst.snd.fst.snd.mk (P.self.snd.fst.mk
        (P.self.snd.snd.mk ((P.self.fst.snd.fst.prevN P.self.fst.snd.snd
            (P.self.snd.fst.mk P.self.fst.snd.fst.snd)).mk
          (P.self.fst.snd.fst.prevN P.self.fst.snd.snd
            (P.self.snd.snd.mk P.self.fst.snd.fst.snd)))))))
  · rintro x ⟨t,d⟩ db ih
    cases t with
    | var => exact (xv _ _ _).symm
    | lam p =>
      change l x d p (prev (T.lam p,d) db (p,d+1)) = f x (T.lam p) d
      rw [ih _ (binder p d),xl]
    | app p q =>
      change a x d p q (prev (p ⬝ q,d) db (p,d)) (prev (p ⬝ q,d) db (q,d)) = f x (p ⬝ q) d
      rw [ih _ (funChild p q d),ih _ (argChild p q d),xa]
theorem P.simple (f : T → β) (v : Nat → β) (l : T → β → β) (a : T → T → β → β → β)
    (xv : ∀ i, f (.var i) = v i)
    (xl : ∀ p, f (.lam p) = l p (f p))
    (xa : ∀ p q, f (p ⬝ q) = a p q (f p) (f q))
    (hv : P v)
    (hl : P (fun z : T × β => l z.1 z.2))
    (ha : P (fun z : T × T × β × β => a z.1 z.2.1 z.2.2.1 z.2.2.2)) :
    P f := by
  have h := P.tree (fun (_ : Nat) t _ => f t) (fun _ _ => v) (fun _ _ => l) (fun _ _ => a)
    (fun _ i _ => xv i) (fun _ p _ => xl p) (fun _ p q _ => xa p q)
    (hv.comp P.self.snd.snd) (hl.comp P.self.snd.snd) (ha.comp P.self.snd.snd)
  exact h.comp ((P.const 0).mk (P.self.mk (P.const 0)))

theorem widthP : P width := by
  apply P.simple _ (· + 1) (fun _ n => n - 1) (fun _ _ => max)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  all_goals numeric []

theorem nodesP : P Finite.nodes := by
  apply P.simple _ (fun _ => 1) (fun _ n => n+1) (fun _ _ m n => m+n+1)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  all_goals numeric []

theorem P.widthN {t : α → T} (h : P t) : P (fun x => width (t x)) := widthP.comp h
theorem P.nodes {t : α → T} (h : P t) : P (fun x => Finite.nodes (t x)) := nodesP.comp h

end TLCA18.Index
