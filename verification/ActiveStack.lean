import ActiveDepth

/-! Cut off any number of permanently pending identity arguments.
The residual run is root active exactly at its recurring minimum. -/
namespace TLCA18.Ber
open Interaction T Realizer

def stack (p : T) : Nat → T
  | 0 => p
  | n+1 => stack p n ⬝ ident

theorem stackAdd (p n m) : stack p (n+m) = stack (stack p n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc,stack,stack,ih]

theorem stackRun {p q} (h : Hs p q) (n) : Hs (stack p n) (stack q n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.left _

theorem stackStep {p q} (h : H p q) (n) : H (stack p n) (stack q n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact .left ih

theorem stackNo {p} (h : ¬ CanLam p) (n) : ¬ CanLam (stack p n) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact app_not_lam ih

theorem longFloor {t l} (h : ¬ CanLam t) (n) (g : Floor (stack t n) l) : n ≤ l.length := by
  induction n generalizing l with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [stack] at g
    cases g with
    | root r => exact (root_iff.mp r ⟨_,.refl,stackNo h n⟩).elim
    | push e f =>
      obtain ⟨_,eq,d⟩ := e.app_inv (stackNo h n)
      cases eq
      exact Nat.succ_le_succ (ih (f.prepend d))

/-- At each stage the bare operator first passes a root redex. No part
of the common suffix of the two stacks is used in the transition. -/
def Moves (p : Nat → T) (d : Nat → Nat) :=
  ∀ n, ∃ a u, Hs (p n) (lam a ⬝ u) ∧ ∀ b, b ≤ d n → b ≤ d (n+1) →
    Hs (stack (a.inst u) (d n-b)) (stack (p (n+1)) (d (n+1)-b))

def residual (p : Nat → T) (d : Nat → Nat) (b n : Nat) := stack (p n) (d n-b)

variable {p : Nat → T} {d : Nat → Nat} {b m : Nat}

theorem Moves.next (h : Moves p d) {n} (a : b ≤ d n) (c : b ≤ d (n+1)) :
    ∃ t, H (residual p d b n) t ∧ Hs t (residual p d b (n+1)) := by
  obtain ⟨v,u,e,g⟩ := h n
  have first : ∃ t, H (p n) t ∧ Hs t (v.inst u) := by
    generalize eq : lam v ⬝ u = r at e
    cases e with
    | refl => exact ⟨_,eq ▸ H.root (b := v) (u := u),.refl⟩
    | step w s => exact ⟨_,w,(eq.symm ▸ s : Hs _ (lam v ⬝ u)).trans H.root.hs⟩
  obtain ⟨_,w,s⟩ := first
  exact ⟨_,stackStep w _,(stackRun s _).trans (g b a c)⟩

theorem Moves.run (h : Moves p d) (a : ∀ n, m ≤ n → b ≤ d n) {n} (l : m ≤ n) :
    Hs (residual p d b m) (residual p d b n) := by
  induction l with
  | refl => exact .refl
  | @step n le ih =>
    obtain ⟨_,w,s⟩ := h.next (a _ le) (a (n+1) (Nat.le.step le))
    exact ih.trans (.step w s)

theorem Moves.noLam (h : Moves p d) (a : ∀ n, m ≤ n → b ≤ d n) :
    ¬ CanLam (residual p d b m) := by
  apply forever (fun i => residual p d b (m+i))
  intro i
  exact h.next (a _ (by omega)) (a _ (by omega))

theorem Moves.root (h : Moves p d) (a : ∀ n, m ≤ n → b ≤ d n) (r : ReturnsTo d b) :
    Root (residual p d b m) := by
  apply recurring (fun i => residual p d b (m+i))
  intro i
  obtain ⟨n,le,e⟩ := r (m+i)
  have u := h.run (m := m+i) (fun z k => a z (by omega)) le
  obtain ⟨v,t,g,w⟩ := h n
  have eq : residual p d b n = p n := by simp [residual,e,stack]
  rw [eq] at u
  refine ⟨v,t,n+1-m,u.trans g,?_⟩
  have z := w b (a n (by omega)) (a (n+1) (by omega))
  rw [e,Nat.sub_self,stack] at z
  rw [show m+(n+1-m) = n+1 by omega]
  exact z

theorem Moves.whole (h : Moves p d) (m : Nat) : Hs (stack (p 0) (d 0)) (stack (p m) (d m)) :=
  h.run (b := 0) (fun _ _ => Nat.zero_le _) (Nat.zero_le m)

theorem Moves.active (h : Moves p d) {X : T → Prop} (x : X ident) :
    SA X (stack (p 0) (d 0)) ↔ Low d := by
  have split (b m) (hb : b ≤ d m) : stack (p m) (d m) = stack (residual p d b m) b := by
    unfold residual
    rw [← stackAdd,Nat.sub_add_cancel hb]
  constructor
  · intro s
    obtain ⟨l,f,_⟩ := floor_iff.mp s
    apply Classical.byContradiction
    intro miss
    obtain ⟨m,a⟩ := noLow (d := d) (l.length+1) (fun i _ r => miss ⟨i,r⟩)
    have u := f.forward (h.whole m)
    rw [split _ _ (a m (Nat.le_refl _))] at u
    exact Nat.not_succ_le_self _ (longFloor (h.noLam a) _ u)
  · intro s
    obtain ⟨b,r,m,a⟩ := leastReturn s
    apply (sa_head (h.whole m)).mpr
    rw [split _ _ (a m (Nat.le_refl _))]
    have go {t} (d : Root t) (i) : Active X (stack t i) := by
      induction i with
      | zero => exact .root d
      | succ _ ih => exact .app ih x
    exact ⟨_,.refl,go (h.root a r) b⟩

theorem Moves.visible (h : Moves p d) (a : ∀ n, 1 ≤ d n) :
    Top (stack (p 0) (d 0)) ∧ ¬ CanLam (stack (p 0) (d 0)) := by
  have u := h.noLam (m := 0) (fun n _ => a n)
  have e : stack (p 0) (d 0) = residual p d 1 0 ⬝ ident := by
    unfold residual
    rw [← stack,← Nat.add_one,Nat.sub_add_cancel (a 0)]
  rw [e]
  exact ⟨⟨_,.refl,u⟩,app_not_lam u⟩

end TLCA18.Ber
