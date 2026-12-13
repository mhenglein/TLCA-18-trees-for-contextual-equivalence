import Labels

/-! A uniform reduction from ∀ i, ∃ k, f i k = true. No bound or
    monotonicity hypothesis on the Boolean matrix. -/
namespace TLCA18.Complexity
open Interaction T Universal Classification Labels Finite

abbrev Matrix := Nat → Nat → Bool
def Total (f : Matrix) := ∀ i, ∃ k, f i k = true

def clock (k : Nat) := pad k beast
def ticks (p : T) := nodes p - nodes beast

variable {p q t A B : T} {i k m : Nat} {f : Matrix}

theorem clockSize (k : Nat) : nodes (clock k) = nodes beast + k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

theorem readTicks (k : Nat) : ticks (clock k) = k := by
  rw [ticks,clockSize,Nat.add_sub_cancel_left]

theorem tick (k : Nat) : Red (clock k) (clock (k+1)) := by
  induction k with
  | zero => exact unfold_beast.red
  | succ k ih => exact ih.lam

theorem advance (h : k ≤ m) : Red (clock k) (clock m) := by
  induction h with
  | refl => exact .refl
  | step _ ih => exact ih.trans (tick _)

theorem uniqueTick (d : Beta (clock k) t) : t = clock (k+1) := by
  induction k generalizing t with
  | zero =>
    have quiet {v} (g : Beta beastBody v) : False := by
      cases g with
      | lam d =>
        cases d with
        | lam e =>
          cases e with
          | left u => cases u
          | right u => cases u
    change Beta (beastBody ⬝ beastBody) t at d
    cases d with
    | root => rfl
    | left h => exact (quiet h).elim
    | right h => exact (quiet h).elim
  | succ k ih =>
    change Beta (.lam (clock k)) t at d
    cases d with
    | lam h => exact congrArg T.lam (ih h)

theorem clockRed (r : Red (clock k) t) : ∃ m, k ≤ m ∧ t = clock m := by
  have general {p q} (e : Steps Beta p q) : ∀ n, p = clock n → ∃ m, n ≤ m ∧ q = clock m := by
    induction e with
    | refl => exact fun n h => ⟨n,Nat.le_refl _,h⟩
    | step a _ ih =>
      rintro n rfl
      obtain ⟨m,b,h⟩ := ih _ (uniqueTick a)
      exact ⟨m,Nat.le_trans (Nat.le_succ n) b,h⟩
  exact general (reduction.mp r) k rfl

theorem different (i k : Nat) : numeral i ≠ clock k := by
  intro e
  have n := numeralNormal i
  rw [e] at n
  have g := congrArg ticks (n.rigid (tick k))
  rw [readTicks,readTicks] at g
  omega

/-- Always admit stage zero. Every other stage needs a finite witness. -/
def allowed (f : Matrix) (i k : Nat) : Bool :=
  decide (k = 0) || (List.range (k+1)).any (f i)

theorem allowed_iff : allowed f i k = true ↔ k = 0 ∨ ∃ j, j ≤ k ∧ f i j = true := by
  simp [allowed,List.any_eq_true,Nat.lt_succ_iff]

def extra (f : Matrix) : T → Bool
  | .lam (.app (.app (.var 0) a) b) =>
    decide (a = numeral (index a) ∧ b = clock (ticks b)) && allowed f (index a) (ticks b)
  | _ => false

def test (f : Matrix) (p : T) := accepts id p || extra f p
def family (f : Matrix) (p : T) := test f p = true

theorem twin (x : twins p) : family f p := Bool.or_eq_true_iff.mpr (.inl x)

theorem seed (b : allowed f i k = true) : family f (pair (numeral i) (clock k)) := by
  simp [family,test,extra,pair,readIndex,readTicks,b]

theorem parse (x : family f p) :
    twins p ∨ ∃ i k, p = pair (numeral i) (clock k) ∧ allowed f i k = true := by
  rcases Bool.or_eq_true_iff.mp x with a|b
  · exact .inl a
  · right
    unfold extra at b
    split at b
    · rename_i u v
      simp at b
      exact ⟨index u,ticks v,by rw [← b.1.1,← b.1.2]; rfl,b.2⟩
    · contradiction

theorem closed (x : family f p) : p.Closed := by
  rcases parse x with a|⟨_,_,rfl,_⟩
  · exact closedTargets (.inr a)
  · exact pairClosed (numeralClosed _) (pad_closed beast_closed _)

theorem admits (x : family f (pair (numeral i) (clock k))) : allowed f i k = true := by
  rcases parse x with a|⟨j,m,e,h⟩
  · obtain ⟨_,_,g⟩ := shape id a
    exact (different i k (by simp [pair] at g; exact g.1.trans g.2.symm)).elim
  · simp [pair] at e
    have u : i = j := by simpa [readIndex] using congrArg index e.1
    have v : k = m := by simpa [readTicks] using congrArg ticks e.2
    exact u.symm ▸ v.symm ▸ h

theorem returning : Returns (family f) ↔ Total f := by
  constructor
  · intro s i
    have x : family f (pair (numeral i) (clock 0)) := seed (allowed_iff.mpr (.inl rfl))
    obtain ⟨_,r,y⟩ := s x (pairRed .refl (tick 0))
    obtain ⟨_,_,rfl,g,t⟩ := unpair r
    obtain ⟨m,le,rfl⟩ := clockRed t
    rw [(numeralNormal i).rigid g] at y
    rcases allowed_iff.mp (admits y) with e | ⟨j,_,h⟩
    · omega
    · exact ⟨j,h⟩
  · intro total p q x r
    rcases parse x with a | ⟨i,k,rfl,_⟩
    · obtain ⟨_,g,y⟩ := twinCriteria.1 a r
      exact ⟨_,g,twin y⟩
    · obtain ⟨_,_,rfl,g,t⟩ := unpair r
      obtain ⟨m,_,rfl⟩ := clockRed t
      obtain ⟨j,b⟩ := total i
      rw [(numeralNormal i).rigid g]
      exact ⟨_,pairRed .refl (advance (Nat.le_max_left m j)),
        seed (allowed_iff.mpr (.inr ⟨j,Nat.le_max_right m j,b⟩))⟩

theorem separates (f : Matrix) : Separates (family f) := by
  intro A B a _ ne
  have e : Edit A B (loop ⬝ A) (loop ⬝ B) := .app (.refl _) (.replace .refl)
  refine .inl ⟨_,_,twin (hit id (loop_closed.app a)),.lam (.app (.refl _) e),?_⟩
  rintro ⟨_,r,x⟩
  obtain ⟨_,_,rfl,g,t⟩ := unpair r
  rcases parse x with y | ⟨i,_,eq,_⟩
  · obtain ⟨_,_,eq⟩ := shape id y
    cases eq
    exact ne (unloop ⟨_,g,t⟩)
  · cases eq
    exact (loop_stack [A]).noWeak ⟨_,g,(numeralNormal i).weak⟩

theorem totalityReduction (f : Matrix) : Recovers (family f) ↔ Total f := by
  rw [classify,returning]
  exact ⟨And.left,fun h => ⟨h,separates f⟩⟩

end TLCA18.Complexity
