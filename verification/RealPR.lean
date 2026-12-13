import Kleene
import TermFolds

namespace TLCA18.Ber
open TLCA18.Index Realizer

/-! Realizers for the numerical primitive-recursive presentation.  The
    numerical pairing used by `Index` is itself definable: first recurse on
    the triangular inverse, then assemble the pairing formula. -/

private theorem realTri : Real Index.tri := by
  apply Real.natRec _ (fun n t : Nat => Nat.succ (Nat.add t n)) 0
  · rfl
  · intro n
    simp [Index.tri]
  · assemble [Real.add,Real.succ,Real.num 0,Real.num 1]
  · exact Real.num 0

private theorem realPred : Real Nat.pred := by
  apply Real.natRec _ (fun n _ : Nat => n) 0
  · rfl
  · intro n
    rfl
  · assemble [Real.id]
  · exact Real.num 0

private theorem realSub : Real Nat.sub := by
  apply Real.flip
  apply Real.natRec _ (fun _ g m => Nat.pred (g m)) id
  · funext m
    rfl
  · intro n
    funext m
    rfl
  · assemble [realPred]
  · exact Real.id

private theorem realSplitPair : Real Index.splitPair := by
  have branch :
      (fun (_ : Nat) (z : Nat × Nat) =>
        if z.2 = 0 then (0,Nat.succ z.1) else
          (Nat.succ z.1,Nat.sub z.2 1)) =
      (fun _ z => Realizer.select (Realizer.equals z.2 0)
        (0,Nat.succ z.1) (Nat.succ z.1,Nat.sub z.2 1)) := by
    funext n z
    by_cases e : z.2 = 0 <;> simp [Realizer.equals,Realizer.select,e]
  apply Real.natRec _
    (fun _ z => if z.2 = 0 then (0,Nat.succ z.1) else
      (Nat.succ z.1,Nat.sub z.2 1))
    (0,0)
  · rfl
  · intro n
    simp [Index.splitPair]
  · rw [branch]
    assemble [Real.select,Real.natEq,Real.pair,Real.fst,Real.snd,
      Real.add,Real.succ,realSub,Real.num 0,Real.num 1]
  · exact Real.ap (Real.ap Real.pair (Real.num 0)) (Real.num 0)

private theorem realL : Real Index.L := by
  change Real (fun n => (Index.splitPair n).1)
  exact Real.combine (Real.const Real.fst) realSplitPair

private theorem realR : Real Index.R := by
  change Real (fun n => (Index.splitPair n).2)
  exact Real.combine (Real.const Real.snd) realSplitPair

private theorem realPair : Real (fun x y : Nat => Index.pair x y) := by
  have sum : Real (fun p : Nat × Nat => p.1 + p.2) := by
    exact Real.combine (Real.combine (Real.const Real.add) Real.fst) Real.snd
  have triSum : Real (fun p : Nat × Nat => Index.tri (p.1 + p.2)) := by
    exact Real.combine (Real.const realTri) sum
  have pair : Real (fun p : Nat × Nat => Index.tri (p.1 + p.2) + p.1) := by
    exact Real.combine (Real.combine (Real.const Real.add) triSum) Real.fst
  change Real (fun x y : Nat => Index.tri (x + y) + x)
  exact Real.curry pair

private theorem realCurry3 {α β γ δ : Type}
    [Model α] [Model β] [Model γ] [Model δ]
    {f : α → β → γ → δ}
    (h : Real (fun p : α × β × γ => f p.1 p.2.1 p.2.2)) : Real f := by
  have reassoc : Real (fun p : (α × β) × γ => (p.1.1,(p.1.2,p.2))) := by
    assemble [Real.pair,Real.fst,Real.snd]
  have k : Real (fun p : (α × β) × γ => f p.1.1 p.1.2 p.2) := by
    simpa using Real.combine (Real.const h) reassoc
  exact Real.curry (Real.curry k)

private theorem realPrec {f g : Nat → Nat} (hf : Real f) (hg : Real g) :
    Real (fun n => Index.fold (Index.R n) (f (Index.L n))
      (fun i a => g (Index.pair (Index.L n) (Index.pair i a)))) := by
  have triple : Real (fun p : Nat × Nat × Nat =>
      g (Index.pair (Index.L p.1) (Index.pair p.2.1 p.2.2))) := by
    assemble [hg,realPair,realL,Real.fst,Real.snd]
  have step : Real (fun n i a =>
      g (Index.pair (Index.L n) (Index.pair i a))) := realCurry3 triple
  have start : Real (fun n => f (Index.L n)) :=
    Real.combine (Real.const hf) realL
  have count : Real (fun n => Index.R n) := realR
  have primNat : Real (@Realizer.primitive Nat) := Real.primitive
  have q0 : Real (fun n => Realizer.primitive (α := Nat) (Index.R n)) := by
    exact Real.combine (Real.const primNat) count
  have q1 : Real (fun n => Realizer.primitive (α := Nat) (Index.R n)
      (fun i a => g (Index.pair (Index.L n) (Index.pair i a)))) := by
    exact Real.combine q0 step
  have q2 : Real (fun n => Realizer.primitive (α := Nat) (Index.R n)
      (fun i a => g (Index.pair (Index.L n) (Index.pair i a))) (f (Index.L n))) := by
    exact Real.combine q1 start
  simpa only [Realizer.unfoldPrimitive,Index.fold] using q2

theorem realPR {f : Nat → Nat} (h : PR f) : Real f := by
  induction h with
  | id => exact Real.id
  | const c => exact Real.const (Real.num c)
  | succ => exact Real.succ
  | fst => exact realL
  | snd => exact realR
  | mk a b ihA ihB =>
    exact Real.combine (Real.combine (Real.const realPair) ihA) ihB
  | comp a b ihA ihB =>
    exact Real.combine (Real.const ihA) ihB
  | prec a b ihA ihB =>
    exact realPrec ihA ihB

theorem realTest {f : Nat → Nat → Nat → Bool}
    (h : P (fun x : Nat × Nat × Nat => f x.1 x.2.1 x.2.2)) : Real f := by
  obtain ⟨p,hp,he⟩ := h
  have hpReal : Real p := realPR hp
  have pProd : Real (fun q : Nat × Nat × Nat =>
      p (Index.pair q.1 (Index.pair q.2.1 q.2.2))) := by
    assemble [hpReal,realPair,Real.fst,Real.snd]
  have bit : Real (fun n : Nat => Realizer.equals n 1) := by
    exact Real.combine
      (Real.combine (Real.const Real.natEq) Real.id)
      (Real.const (Real.num 1))
  have outProd : Real (fun q : Nat × Nat × Nat =>
      Realizer.equals (p (Index.pair q.1 (Index.pair q.2.1 q.2.2))) 1) :=
    Real.combine
      (f := fun _ : Nat × Nat × Nat => fun n : Nat => Realizer.equals n 1)
      (g := fun q : Nat × Nat × Nat =>
        p (Index.pair q.1 (Index.pair q.2.1 q.2.2)))
      (Real.const bit) pProd
  have out : Real
      (fun x y z : Nat => Realizer.equals (p (Index.pair x (Index.pair y z))) 1) :=
    realCurry3 outProd
  have eq : (fun x y z : Nat =>
      Realizer.equals (p (Index.pair x (Index.pair y z))) 1) = f := by
    funext x y z
    have q := he (x,y,z)
    simp only [codePair,codeNat] at q
    cases b : f x y z
    · have q0 : p (Index.pair x (Index.pair y z)) = 0 := by
        rw [b] at q
        change p (Index.pair x (Index.pair y z)) = (if false then 1 else 0) at q
        simpa using q
      simp [Realizer.equals,q0]
    · have q1 : p (Index.pair x (Index.pair y z)) = 1 := by
        rw [b] at q
        change p (Index.pair x (Index.pair y z)) = (if true then 1 else 0) at q
        simpa using q
      simp [Realizer.equals,q1]
  rw [← eq]
  exact out

end TLCA18.Ber
