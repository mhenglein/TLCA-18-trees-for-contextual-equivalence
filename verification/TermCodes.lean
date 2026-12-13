import ListCodes
import Upper

/-! A numbering of all finite de Bruijn terms. Throughout this file the
input is syntax and can contain free indices. -/
namespace TLCA18.Index
open Interaction T

def serial : T → Nat
  | .var i => pair 0 i
  | .lam b => pair 1 (serial b)
  | .app a b => pair (serial a + 2) (serial b)

theorem split_lt (n : Nat) (p : 0 < L n) : R n < n := by
  have le (i : Nat) : i ≤ tri i := by cases i <;> simp [tri] <;> omega
  have h := join n
  unfold pair at h
  have := le (L n + R n)
  omega

def parse (n : Nat) : T :=
  match _h : L n with
  | 0 => .var (R n)
  | 1 => .lam (parse (R n))
  | k+2 => .app (parse k) (parse (R n))
termination_by n
decreasing_by
  · exact split_lt _ (by omega)
  · have e := (components (L n) (R n)).1
    rw [join] at e
    omega
  · exact split_lt _ (by omega)

theorem parse_serial (p : T) : parse (serial p) = p := by
  induction p <;> rw [serial,parse] <;> split <;> simp_all

theorem serial_parse (n : Nat) : serial (parse n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [parse]
    split
    · rename_i e; rw [serial,← e,join]
    · rename_i e; rw [serial,ih _ (split_lt _ (by omega)),← e,join]
    · rename_i k e
      change L n = k+2 at e
      have l := (components (L n) (R n)).1
      rw [join] at l
      rw [serial,ih k (by omega),ih _ (split_lt _ (by omega)),← e,join]

instance : Enc T where
  code := serial
  inj e := by simpa only [parse_serial] using congrArg parse e

instance : Full T := ⟨parse,serial_parse⟩

@[simp] theorem codeVar (i : Nat) : code (T.var i) = pair 0 i := rfl
@[simp] theorem codeLam (b : T) : code (T.lam b) = pair 1 (code b) := rfl
@[simp] theorem codeApp (a b : T) : code (a ⬝ b) = pair (code a + 2) (code b) := rfl

def splitT {β : Type} (t : T) (v : Nat → β) (l : T → β) (a : T → T → β) : β :=
  match t with
  | .var i => v i
  | .lam b => l b
  | .app p q => a p q

variable {α β : Type} [Enc α] [Enc β]
namespace P

theorem var {n : α → Nat} (k : P n) : P (fun x => T.var (n x)) := by
  obtain ⟨_,u,h⟩ := k
  exact ⟨_,(PR.const 0).mk u,fun x => by rw [h]; rfl⟩

theorem lam {b : α → T} (k : P b) : P (fun x => T.lam (b x)) := by
  obtain ⟨_,u,h⟩ := k
  exact ⟨_,(PR.const 1).mk u,fun x => by rw [h]; rfl⟩

theorem app {a b : α → T} (k : P a) (j : P b) : P (fun x => a x ⬝ b x) := by
  obtain ⟨_,u,h⟩ := k
  obtain ⟨_,w,i⟩ := j
  exact ⟨_,(u.plus (PR.const 2)).mk w,fun x => by rw [h,i]; rfl⟩

theorem casesT {t : α → T} {v : α → Nat → β} {l : α → T → β} {a : α → T → T → β}
    (h : P t)
    (r : P (fun p : α × Nat => v p.1 p.2))
    (s : P (fun p : α × T => l p.1 p.2))
    (u : P (fun p : α × T × T => a p.1 p.2.1 p.2.2)) :
    P (fun x => splitT (t x) (v x) (l x) (a x)) := by
  have e (x : α) (b : T) : splitT b (v x) (l x) (a x) =
      if decide (L (code b) = 0) then v x (R (code b)) else
      if decide (L (code b) = 1) then l x (read (R (code b))) else
      a x (read (L (code b) - 2)) (read (R (code b))) := by
    cases b <;> simp [splitT]
  simp only [e]
  exact (h.encode.leftN.test (const 0)).select (r.comp (self.mk h.encode.rightN))
    ((h.encode.leftN.test (const 1)).select (s.comp (self.mk h.encode.rightN.decode))
      (u.comp (self.mk ((h.encode.leftN.minus (const 2)).decode.mk h.encode.rightN.decode))))

end P

private theorem descend (i j k d : Nat) (h : i < j) (g : d ≤ k+1) :
    pair i d < pair j k := by
  have inc (u v : Nat) (e : u ≤ v) : tri u ≤ tri v := by
    induction e with
    | refl => exact Nat.le_refl _
    | step _ ih => rw [tri]; omega
  have := inc (i+d) (j+k) (by omega)
  unfold pair
  omega

theorem binder (t : T) (k : Nat) : code (t,k+1) < code (lam t,k) := by
  apply descend _ _ k _ _ (Nat.le_refl _)
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (right 1 (code t)).symm) (split_lt _ (by simp))

theorem funChild (p q : T) (k : Nat) : code (p,k) < code (p ⬝ q,k) := by
  apply descend _ _ k k _ (Nat.le_succ _)
  rw [codeApp]
  exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) (components _ _).1

theorem argChild (p q : T) (k : Nat) : code (q,k) < code (p ⬝ q,k) := by
  apply descend _ _ k k _ (Nat.le_succ _)
  rw [codeApp]
  exact Nat.lt_of_le_of_lt (Nat.le_of_eq (right _ (code q)).symm) (split_lt _ (by simp))

end TLCA18.Index
