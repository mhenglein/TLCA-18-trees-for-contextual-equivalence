import Completeness

/-! A total enumeration of the primitive recursive schemes. Each positive
tag has two strictly earlier subprograms. Tag zero selects a basic map. -/
namespace TLCA18.Index.Scheme

def basic (k x : Nat) :=
  if k = 0 then x else if k = 1 then x+1 else
  if k = 2 then L x else if k = 3 then R x else k-4

def recursor (f g : Nat → Nat) (x : Nat) :=
  fold (R x) (f (L x)) fun i a => g (pair (L x) (pair i a))

def op (k : Nat) (f g : Nat → Nat) :=
  if k = 1 then (fun x => pair (f x) (g x)) else
  if k = 2 then (fun x => f (g x)) else recursor f g

theorem earlier {n : Nat} (h : L n ≠ 0) :
    L (R n) < n ∧ R (R n) < n := by
  have a := components (L (R n)) (R (R n))
  rw [join] at a
  have := split_lt n (Nat.pos_of_ne_zero h)
  omega

def eval (n : Nat) : Nat → Nat :=
  if _h : L n = 0 then basic (R n)
  else op (L n) (eval (L (R n))) (eval (R (R n)))
termination_by n
decreasing_by
  · exact (earlier _h).1
  · exact (earlier _h).2

theorem primitive (e) : PR (eval e) := by
  induction e using Nat.strongRecOn with
  | ind e ih =>
    rw [eval]
    split
    · unfold basic
      split
      · exact PR.id
      · split
        · exact PR.id.inc
        · split
          · exact PR.fst
          · split
            · exact PR.snd
            · exact PR.const _
    · rename_i h
      have a := ih _ (earlier h).1
      have b := ih _ (earlier h).2
      unfold op
      split
      · exact a.mk b
      · split
        · exact a.comp b
        · exact a.prec b

def atom (k : Nat) := pair 0 k
def node (tag a b : Nat) := pair tag (pair a b)

theorem atAtom (k : Nat) : eval (atom k) = basic k := by
  rw [eval]; simp [atom]

theorem atNode (k a b : Nat) (h : k ≠ 0) :
    eval (node k a b) = op k (eval a) (eval b) := by
  rw [eval]; simp [node,h]

theorem expresses {f} (h : PR f) : ∃ e, eval e = f := by
  induction h with
  | id => exact ⟨atom 0,by rw [atAtom]; rfl⟩
  | const c =>
    refine ⟨atom (c+4),?_⟩
    rw [atAtom]
    funext x; simp [basic]
  | succ => exact ⟨atom 1,by rw [atAtom]; rfl⟩
  | fst => exact ⟨atom 2,by rw [atAtom]; rfl⟩
  | snd => exact ⟨atom 3,by rw [atAtom]; rfl⟩
  | mk _ _ u v =>
    obtain ⟨a,rfl⟩ := u; obtain ⟨b,rfl⟩ := v
    exact ⟨node 1 a b,atNode _ _ _ (by decide)⟩
  | comp _ _ u v =>
    obtain ⟨a,rfl⟩ := u; obtain ⟨b,rfl⟩ := v
    exact ⟨node 2 a b,atNode _ _ _ (by decide)⟩
  | prec _ _ u v =>
    obtain ⟨a,rfl⟩ := u; obtain ⟨b,rfl⟩ := v
    exact ⟨node 3 a b,atNode _ _ _ (by decide)⟩

def fixArg (e n : Nat) := node 2 e (node 1 (atom (n+4)) (atom 0))

theorem fixPR (e : Nat) : PR (fixArg e) :=
  (PR.const 2).mk ((PR.const e).mk ((PR.const 1).mk
    (((PR.const 0).mk (PR.id.plus (PR.const 4))).mk (PR.const (atom 0)))))

theorem fixed (e n x : Nat) : eval (fixArg e n) x = eval e (pair n x) := by
  unfold fixArg
  rw [atNode _ _ _ (by decide),atNode _ _ _ (by decide),atAtom,atAtom]
  simp [op,basic]

theorem recursion_zero (f g : Nat → Nat) (n) : recursor f g (pair n 0) = f n := by
  rw [recursor,left,right]; rfl

theorem recursion_step (f g : Nat → Nat) (n m) :
    recursor f g (pair n (m+1)) = g (pair n (pair m (recursor f g (pair n m)))) := by
  simp only [recursor,left,right]
  rfl

end TLCA18.Index.Scheme
