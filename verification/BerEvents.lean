import Kleene

/-! Turn ∃ j ∀ k into eventual silence. At time n the current candidate
is discarded exactly when one of 0,...,n refutes it. -/
namespace TLCA18.Ber
open Index Levels

def Quiet (g : Nat → Bool) := ∃ m, ∀ n, m ≤ n → g n = false

def refuted (f : Nat → Nat → Bool) (n j : Nat) :=
  (List.range (n+1)).any fun k => !f j k

def guess (f : Nat → Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if refuted f n (guess f n) then guess f n + 1 else guess f n

def event (f : Nat → Nat → Bool) (n : Nat) := refuted f n (guess f n)

variable {f : Nat → Nat → Bool}

theorem silent {n j} : refuted f n j = false ↔ ∀ k, k ≤ n → f j k = true := by
  simp [refuted,List.any_eq_false,Nat.lt_succ_iff]

theorem advance (n) : guess f (n+1) =
    if event f n then guess f n + 1 else guess f n := by rw [guess]; rfl

theorem quiet_iff : Quiet (event f) ↔ ∃ j, ∀ k, f j k = true := by
  constructor
  · rintro ⟨m,h⟩
    have stable (s : Nat) : guess f (m+s) = guess f m := by
      induction s with
      | zero => rfl
      | succ s ih =>
        rw [← Nat.add_assoc,advance,h _ (by omega),ite_eq_right (by decide),ih]
    refine ⟨guess f m,fun k => ?_⟩
    rw [← stable k]
    exact silent.mp (h (m+k) (by omega)) k (by omega)
  · rintro ⟨j,good⟩
    have cap (n) : guess f n ≤ j := by
      induction n with
      | zero => exact Nat.zero_le _
      | succ n ih =>
        rw [advance]
        split
        next a =>
          have ne : guess f n ≠ j := by
            intro eq
            unfold event at a
            rw [eq,silent.mpr (fun k _ => good k)] at a
            contradiction
          omega
        next => exact ih
    have mono {i l} (e : i ≤ l) : guess f i ≤ guess f l := by
      induction e with
      | refl => exact Nat.le_refl _
      | step h ih => rw [advance]; split <;> omega
    have peak (b : Nat) (bound : ∀ n, guess f n ≤ b) :
        ∃ m, ∀ n, guess f n ≤ guess f m := by
      induction b with
      | zero => exact ⟨0,bound⟩
      | succ b ih =>
        by_cases e : ∃ m, guess f m = b+1
        · obtain ⟨m,d⟩ := e; exact ⟨m,d.symm ▸ bound⟩
        · exact ih (fun n => Nat.le_of_lt_succ (Nat.lt_of_le_of_ne
            (bound n) (fun u => e ⟨n,u⟩)))
    obtain ⟨m,s⟩ := peak j cap
    refine ⟨m,fun n h => ?_⟩
    have a := Nat.le_trans (s (n+1)) (mono h)
    rw [advance] at a
    split at a
    · omega
    · exact Bool.eq_false_iff.mpr ‹_›

theorem eventP {F : Nat → Input} (h : MatrixPR F) :
    P (fun z : Nat × Nat × Nat => event (F z.1 z.2.1) z.2.2) := by
  have a : P (fun z : (Nat × Nat) × Nat => guess (F z.1.1 z.1.2) z.2) := by
    apply P.iter (u := fun p : Nat × Nat => guess (F p.1 p.2))
      (s := fun p n j => if refuted (F p.1 p.2) n j then j+1 else j)
      (P.const 0) _ (fun _ _ => by rw [guess])
    unfold refuted
    numeric [h.applyAt]
  have b : P (fun z : Nat × Nat × Nat => guess (F z.1 z.2.1) z.2.2) :=
    a.comp ((P.self.fst.mk P.self.snd.fst).mk P.self.snd.snd)
  unfold event refuted
  apply P.any (P.self.snd.snd.plus (P.const 1)).range
  exact (h.applyAt P.self.fst.fst P.self.fst.snd.fst (b.comp P.self.fst) P.self.snd).neg

end TLCA18.Ber
