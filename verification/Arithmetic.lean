import Numeric

/-! Closure lemmas, with products and other finite data coded by naturals. -/
namespace TLCA18.Index
namespace PR
variable {f g h : Nat → Nat}

theorem plus (a : PR f) (b : PR g) : PR (fun n => f n + g n) := by
  have d (n m : Nat) : fold m n (fun _ z => z+1) = n+m := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg Nat.succ ih
  exact (show (fun n => fold (g n) (f n) (fun _ z => z+1)) = _ from
    funext fun n => d (f n) (g n)) ▸
      loop (s := fun _ _ z => z+1) b a snd.r.inc

theorem mult (a : PR f) (b : PR g) : PR (fun n => f n * g n) := by
  have d (n m : Nat) : fold m 0 (fun _ z => z+n) = n*m := by
    induction m with
    | zero => rfl
    | succ m ih => exact congrArg (· + n) ih
  simpa only [d] using loop (s := fun n _ z => z+f n) b (const 0) (snd.r.plus (a.comp fst))

theorem predecessor (a : PR f) : PR (fun n => (f n).pred) := by
  have d (n : Nat) : fold n 0 (fun i _ => i) = n.pred := by cases n <;> rfl
  simpa only [d] using loop (s := fun _ i _ => i) a (const 0) snd.l

theorem minus (a : PR f) (b : PR g) : PR (fun n => f n - g n) := by
  have d (n m : Nat) : fold m n (fun _ z => z.pred) = n-m := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change (fold m n (fun _ z => z.pred)).pred = _
      rw [ih,Nat.pred_eq_sub_one]; omega
  simpa only [d] using loop (s := fun _ _ z => z.pred) b a snd.r.predecessor

theorem branch (a : PR f) (b : PR g) (c : PR h) :
    PR (fun n => if f n = 0 then g n else h n) := by
  have d (i u v : Nat) : fold i u (fun _ _ => v) = if i = 0 then u else v := by
    cases i <;> rfl
  simpa only [d] using loop (s := fun n _ _ => h n) a b (c.comp fst)

theorem equal (a : PR f) (b : PR g) : PR (fun n => if f n = g n then 1 else 0) := by
  have h (i j : Nat) : i-j+(j-i) = 0 ↔ i=j := by omega
  simpa only [h] using ((a.minus b).plus (b.minus a)).branch (const 1) (const 0)

end PR

class Enc (α : Type) where
  code : α → Nat
  inj : ∀ {x y}, code x = code y → x = y

export Enc (code)

class Full (α : Type) [Enc α] where
  read : Nat → α
  fill : ∀ n, code (read n) = n

export Full (read fill)

variable {α β γ δ : Type} [Enc α] [Enc β] [Enc γ] [Enc δ]

@[simp] theorem recover [Full α] (x : α) : read (code x) = x := Enc.inj (fill _)

instance : Enc Nat := ⟨id, fun e => e⟩
instance : Full Nat := ⟨id, fun _ => rfl⟩
instance : Enc Bool where
  code b := if b then 1 else 0
  inj := by intro a b; cases a <;> cases b <;> simp

instance : Enc (α × β) where
  code x := pair (code x.1) (code x.2)
  inj := by
    intro x y h
    exact Prod.ext (Enc.inj (by simpa using congrArg L h))
      (Enc.inj (by simpa using congrArg R h))

instance [Full α] [Full β] : Full (α × β) where
  read n := (read (L n),read (R n))
  fill n := by
    change pair (code (read (L n) : α)) (code (read (R n) : β)) = n
    rw [fill,fill,join]

@[simp] theorem codeNat (x : Nat) : code x = x := rfl
@[simp] theorem codePair (x : α) (y : β) : code (x,y) = pair (code x) (code y) := rfl

/-- A single primitive recursive numerical program on all represented inputs. -/
def P (f : α → β) := ∃ p, PR p ∧ ∀ x, p (code x) = code (f x)

namespace P
variable {f : α → β} {g : α → γ}

theorem self : P (fun x : α => x) := ⟨id,PR.id,fun _ => rfl⟩
theorem const (v : β) : P (fun _ : α => v) := ⟨_,PR.const (code v),fun _ => rfl⟩
theorem ofPR {p} (a : PR p) : P p := ⟨p,a,fun _ => rfl⟩
theorem num {p : Nat → Nat} (a : P p) : PR p := by
  obtain ⟨u,h,d⟩ := a
  exact (show u=p from funext d) ▸ h

theorem comp {k : β → γ} (b : P k) (a : P f) : P (fun x => k (f x)) := by
  obtain ⟨_,u,c⟩ := a
  obtain ⟨_,v,d⟩ := b
  exact ⟨_,v.comp u,fun x => by rw [c,d]⟩

theorem mk (a : P f) (b : P g) : P (fun x => (f x,g x)) := by
  obtain ⟨_,u,c⟩ := a
  obtain ⟨_,v,d⟩ := b
  exact ⟨_,u.mk v,fun x => by rw [c,d]; rfl⟩

theorem fst {a : α → β × γ} (u : P a) : P (fun x => (a x).1) := by
  obtain ⟨_,v,d⟩ := u
  exact ⟨_,v.l,fun x => by rw [d]; exact left _ _⟩

theorem snd {a : α → β × γ} (u : P a) : P (fun x => (a x).2) := by
  obtain ⟨_,v,d⟩ := u
  exact ⟨_,v.r,fun x => by rw [d]; exact right _ _⟩

theorem encode (a : P f) : P (fun x => code (f x)) := a
theorem decode [Full β] {n : α → Nat} (a : P n) : P (fun x => (read (n x) : β)) := by
  obtain ⟨_,h,k⟩ := a
  exact ⟨_,h,fun x => by rw [fill]; exact k x⟩

theorem test [DecidableEq β] {t : α → β} (a : P f) (b : P t) :
    P (fun x => decide (f x = t x)) := by
  obtain ⟨_,u,c⟩ := a
  obtain ⟨_,v,d⟩ := b
  refine ⟨_,u.equal v,fun x => ?_⟩
  rw [c,d]
  by_cases e : f x = t x
  · simp [e]; rfl
  · simp [mt Enc.inj e,e]; rfl

theorem select {q : α → Bool} {t : α → β} (z : P q) (a : P f) (b : P t) :
    P (fun x => if q x then f x else t x) := by
  obtain ⟨_,w,e⟩ := z
  obtain ⟨_,u,c⟩ := a
  obtain ⟨_,v,d⟩ := b
  refine ⟨_,w.branch v u,fun x => ?_⟩
  simp only [e,c,d]; cases q x <;> rfl

variable {a b : α → Nat}

theorem plus (h : P a) (k : P b) : P (fun x => a x + b x) := by
  obtain ⟨_,u,c⟩ := h
  obtain ⟨_,v,d⟩ := k
  exact ⟨_,u.plus v,fun x => by rw [c,d]; rfl⟩

theorem minus (h : P a) (k : P b) : P (fun x => a x - b x) := by
  obtain ⟨_,u,c⟩ := h
  obtain ⟨_,v,d⟩ := k
  exact ⟨_,u.minus v,fun x => by rw [c,d]; rfl⟩

theorem times (h : P a) (k : P b) : P (fun x => a x * b x) := by
  obtain ⟨_,u,c⟩ := h
  obtain ⟨_,v,d⟩ := k
  exact ⟨_,u.mult v,fun x => by rw [c,d]; rfl⟩

theorem pairing (h : P a) (k : P b) : P (fun x => pair (a x) (b x)) := (h.mk k).encode

theorem leftN (h : P a) : P (fun x => L (a x)) := (ofPR PR.fst).comp h
theorem rightN (h : P a) : P (fun x => R (a x)) := (ofPR PR.snd).comp h

theorem maxN (h : P a) (k : P b) : P (fun x => max (a x) (b x)) := by
  rw [show (fun x => max (a x) (b x)) = fun x => a x + (b x - a x) by funext; omega]
  exact h.plus (k.minus h)

variable {b c : α → Bool}
theorem neg (h : P b) : P (fun x => !(b x)) := by
  have u : P Bool.not := by
    have e : Bool.not = fun b => if b then false else true := by funext b; cases b <;> rfl
    rw [e]; exact self.select (const _) (const _)
  exact u.comp h

theorem conj (h : P b) (k : P c) : P (fun x => b x && c x) := by
  have e : (fun x => b x && c x) = fun x => if b x then c x else false := by
    funext x; cases b x <;> rfl
  rw [e]; exact h.select k (const _)

theorem disj (h : P b) (k : P c) : P (fun x => b x || c x) := by
  have e : (fun x => b x || c x) = fun x => if b x then true else c x := by
    funext x; cases b x <;> rfl
  rw [e]; exact h.select (const _) k

/-- Recurse on a natural, retaining a fixed parameter of any encoded type. -/
theorem iter {u : α → Nat → β} {s : α → Nat → β → β}
    (z : P (fun x => u x 0))
    (step : P (fun p : α × Nat × β => s p.1 p.2.1 p.2.2))
    (eq : ∀ x i, u x (i+1) = s x i (u x i)) :
    P (fun p : α × Nat => u p.1 p.2) := by
  obtain ⟨_,h,a⟩ := z
  obtain ⟨g,k,b⟩ := step
  refine ⟨_,h.prec k,?_⟩
  rintro ⟨x,n⟩
  simp only [codePair,codeNat,left,right]
  induction n with
  | zero => exact a x
  | succ n ih =>
    rw [eq]
    have t := b (x,n,u x n)
    simp only [codePair,codeNat] at t
    exact (congrArg (fun v => g (pair (code x) (pair n v))) ih).trans t

end P
end TLCA18.Index
