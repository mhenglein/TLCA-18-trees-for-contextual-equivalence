import Arithmetic

namespace TLCA18.Index
variable {α β γ δ : Type} [Enc α] [Enc β] [Enc γ] [Enc δ]

def skip (h : Nat) : Nat → Nat
  | 0 => h
  | i+1 => R (skip h i)

theorem P.skipN {h i : α → Nat} (a : P h) (b : P i) :
    P (fun x => skip (h x) (i x)) :=
  (P.iter (u := skip) (s := fun _ _ z => R z) P.self
    P.self.snd.snd.rightN (fun _ _ => rfl)).comp (a.mk b)

def prev [Full γ] (x : β) (db : Nat) (y : β) : γ :=
  read (L (skip db (code x - (code y + 1))))

theorem P.prevN [Full γ] {x y : α → β} {d : α → Nat}
    (a : P x) (b : P d) (c : P y) : P (fun i => (prev (x i) (d i) (y i) : γ)) :=
  (b.skipN (a.encode.minus (c.encode.plus (P.const 1)))).leftN.decode

private def table [Full β] (s : α → β → Nat → γ) (a : α) : Nat → Nat
  | 0 => 0
  | n+1 => let db := table s a n
           pair (code (s a (read n) db)) db

private theorem tableP [Full β] {s : α → β → Nat → γ}
    (k : P (fun p : α × β × Nat => s p.1 p.2.1 p.2.2)) :
    P (fun p : α × Nat => table s p.1 p.2) := by
  apply P.iter (u := table s) (s := fun x i d => pair (code (s x (read i) d)) d)
    (P.const 0) _ (fun _ _ => rfl)
  exact (k.comp (P.self.fst.mk (P.self.snd.fst.decode.mk P.self.snd.snd))).encode.pairing
    P.self.snd.snd

/-- Course-of-values recursion. Index i stores all earlier answers in reverse order.
Only recursive calls at strictly smaller codes need to be correct. -/
theorem P.course [Full β] [Full γ] (u : α → β → γ) (s : α → β → Nat → γ)
    (k : P (fun p : α × β × Nat => s p.1 p.2.1 p.2.2))
    (eq : ∀ a x db, (∀ y, code y < code x → prev x db y = u a y) → s a x db = u a x) :
    P (fun p : α × β => u p.1 p.2) := by
  have correct (a : α) (n : Nat) (y : β) (l : code y < n) :
      L (skip (table s a n) (n - (code y + 1))) = code (u a y) := by
    induction n generalizing y with
    | zero => omega
    | succ n ih =>
      by_cases e : n = code y
      · subst n
        rw [Nat.sub_self,skip,table,left,recover,eq]
        intro z d
        rw [prev,ih _ d,recover]
      · have r : code y < n := by omega
        rw [show n+1 - (code y+1) = n - (code y+1) + 1 by omega,skip]
        have drop : R (table s a (n+1)) = table s a n := by rw [table,right]
        have shift (h i : Nat) : R (skip h i) = skip (R h) i := by
          induction i with
          | zero => rfl
          | succ i u => rw [skip,u,skip]
        rw [shift,drop,ih _ r]
  have last : (fun p : α × β => u p.1 p.2) =
      fun p : α × β => s p.1 p.2 (table s p.1 (code p.2)) := by
    funext p
    symm
    apply eq
    intro y d
    rw [prev,correct _ _ _ d,recover]
  rw [last]
  exact k.comp (P.self.fst.mk (P.self.snd.mk
    ((tableP k).comp (P.self.fst.mk P.self.snd.encode))))

end TLCA18.Index
