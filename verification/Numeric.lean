import Std

/-! Unary primitive recursion in the paired presentation. -/
namespace TLCA18.Index

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + n + 1

def pair (x y : Nat) := tri (x+y) + x

def splitPair : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 =>
    let z := splitPair n
    if z.2 = 0 then (0,z.1+1) else (z.1+1,z.2-1)

def L (n : Nat) := (splitPair n).1
def R (n : Nat) := (splitPair n).2

theorem split_tri (n) : splitPair (tri n) = (0,n) := by
  have row (k : Nat) (h : splitPair (tri k) = (0,k)) (a b : Nat) (e : a+b = k) :
      splitPair (tri k+a) = (a,b) := by
    induction a generalizing b with
    | zero => simpa [show b = k by omega] using h
    | succ a ih => rw [← Nat.add_assoc,splitPair,ih (b+1) (by omega)]; simp
  induction n with
  | zero => rfl
  | succ n ih => rw [tri,splitPair,row n ih n 0 rfl]; simp

@[simp] theorem split_pair (a b : Nat) : splitPair (pair a b) = (a,b) := by
  induction a generalizing b with
  | zero => simp [pair,split_tri]
  | succ a ih =>
    rw [show pair (a+1) b = pair a (b+1)+1 by unfold pair; rw [show a+1+b=a+(b+1) by omega]; omega,
      splitPair,ih]; simp

@[simp] theorem left (a b) : L (pair a b) = a := by simp [L]
@[simp] theorem right (a b) : R (pair a b) = b := by simp [R]

@[simp] theorem join (n) : pair (L n) (R n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold L R at *
    rw [splitPair]
    generalize splitPair n = z at *
    obtain ⟨a,b⟩ := z
    cases b with
    | zero => simp [pair,tri] at *; omega
    | succ b => simp [pair] at *; rw [show a+1+b=a+(b+1) by omega]; omega

theorem components (a b) : a ≤ pair a b ∧ b ≤ pair a b := by
  have h (n : Nat) : n ≤ tri n := by cases n <;> simp [tri] <;> omega
  have := h (a+b)
  unfold pair
  omega

def fold (n z : Nat) (s : Nat → Nat → Nat) : Nat := Nat.rec z s n

inductive PR : (Nat → Nat) → Prop where
  | id : PR id
  | const (c : Nat) : PR (fun _ => c)
  | succ : PR Nat.succ
  | fst : PR L
  | snd : PR R
  | mk {f g} : PR f → PR g → PR (fun n => pair (f n) (g n))
  | comp {f g} : PR f → PR g → PR (fun n => f (g n))
  | prec {f g} : PR f → PR g →
      PR (fun n => fold (R n) (f (L n)) (fun i a => g (pair (L n) (pair i a))))

namespace PR
variable {f g h k : Nat → Nat}

theorem l (a : PR f) : PR (fun n => L (f n)) := fst.comp a
theorem r (a : PR f) : PR (fun n => R (f n)) := snd.comp a
theorem inc (a : PR f) : PR (fun n => f n + 1) := succ.comp a

theorem loop {s : Nat → Nat → Nat → Nat} (a : PR f) (b : PR g)
    (c : PR (fun n => s (L n) (L (R n)) (R (R n)))) :
    PR (fun n => fold (f n) (g n) (s n)) := by
  have u := (prec b c).comp (id.mk a)
  simpa only [_root_.id, left,right,fun x => show (fun i a => s x i a) = s x from rfl] using u

end PR
end TLCA18.Index
