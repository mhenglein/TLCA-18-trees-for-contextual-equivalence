import TreeRec

namespace TLCA18.Index
open Interaction T

private def move (k d i : Nat) := if decide (i+1-d = 0) then i else i+k

private theorem move_up (k d) : upRen (move k d) = move k (d+1) := by
  funext i
  cases i with
  | zero => simp [upRen,move]
  | succ i =>
    simp [move,upRen]
    split <;> omega

theorem shiftP : P (fun p : Nat × T × Nat => p.2.1.ren (move p.1 p.2.2)) := by
  apply P.tree (fun k t d => t.ren (move k d)) (fun k d i => .var (move k d i))
    (fun _ _ _ b => .lam b) (fun _ _ _ _ p q => p ⬝ q)
  · intros; rfl
  · intros; rw [ren_lam,move_up]
  · intros; rfl
  · unfold move; numeric []
  · numeric []
  · numeric []

variable {α : Type} [Enc α]

theorem P.shift {u : α → T} {d : α → Nat} (h : P u) (k : P d) :
    P (fun x => (u x).ren (fun i => i + d x)) := by
  have e (n : Nat) : move n 0 = fun i => i+n := by funext i; simp [move]
  simpa only [e] using shiftP.comp (k.mk (h.mk (P.const 0)))

/-- The environment after passing d binders in (λ.b) u. -/
def replaceAt (u : T) (d i : Nat) : T :=
  if decide (i+1-d = 0) then .var i else
  if decide (i=d) then u.ren (fun j => j+d) else .var (i-1)

theorem replace_zero (u : T) : replaceAt u 0 = ext u T.var := by
  funext i
  cases i with
  | zero =>
    have e : (fun j : Nat => j+0) = id := rfl
    simp only [replaceAt,ext,e,ren_id]
    rfl
  | succ i => simp [replaceAt,ext]

theorem replace_up (u : T) (d : Nat) : up (replaceAt u d) = replaceAt u (d+1) := by
  funext i
  cases i with
  | zero => simp [up,ext,replaceAt]
  | succ i =>
    simp [up,ext,replaceAt]
    split
    · rfl
    · split
      · rw [ren_ren]; rfl
      · rw [ren_var]
        exact congrArg T.var (by omega)

theorem substitution : P (fun p : T × T × Nat => p.2.1.sub (replaceAt p.1 p.2.2)) := by
  apply P.tree (fun u t d => t.sub (replaceAt u d)) replaceAt
    (fun _ _ _ b => .lam b) (fun _ _ _ _ p q => p ⬝ q)
  · intros; rfl
  · intros; rw [sub_lam,replace_up]
  · intros; rfl
  · unfold replaceAt; numeric [P.shift]
  · numeric []
  · numeric []

theorem P.inst {u b : α → T} (h : P b) (k : P u) :
    P (fun x => (b x).inst (u x)) := by
  simpa only [T.inst,replace_zero] using substitution.comp (k.mk (h.mk (P.const 0)))

theorem P.root {u b : α → T} (h : P b) (k : P u) :
    P (fun x => Upper.root (b x) (u x)) := by
  have e (b u : T) : Upper.root b u =
      splitT b (fun _ => []) (fun p => [p.inst u]) (fun _ _ => []) := by cases b <;> rfl
  simp only [e]
  apply P.casesT h (P.const []) _ (P.const [])
  exact (P.self.snd.inst (k.comp P.self.fst)).cons (P.const [])

theorem nextP : P Upper.next := by
  apply P.simple _ (fun _ => []) (fun _ l => l.map T.lam)
    (fun f a l r => Upper.root f a ++ l.map (· ⬝ a) ++ r.map (f ⬝ ·))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  · exact P.const _
  · numeric []
  · numeric [P.root]

theorem P.next {t : α → T} (a : P t) : P (fun x => Upper.next (t x)) := nextP.comp a

end TLCA18.Index
