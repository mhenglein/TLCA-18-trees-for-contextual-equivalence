import Diagonal

/-! The exact numerical semidecision used in the diagonal. No assumption
    of an oracle, reflection or a term that evaluates arbitrary Lean code. -/
namespace TLCA18.Coding
open Interaction T Classification Levels Diagonal

def pair (a b : Nat) := (a+b)*(a+b)+a

theorem increasing {a b c d : Nat} (h : a + b < c + d) : pair a b < pair c d := by
  have l := Nat.mul_le_mul (show a+b+1 ≤ c+d from h) (show a+b+1 ≤ c+d from h)
  rw [Nat.mul_add,Nat.mul_one,Nat.add_mul,Nat.one_mul] at l
  unfold pair
  omega

theorem inject {a b c d : Nat} (h : pair a b = pair c d) : a = c ∧ b = d := by
  have e : a+b = c+d := by
    rcases Nat.lt_trichotomy (a+b) (c+d) with l|e|l
    · exact (Nat.ne_of_lt (increasing l) h).elim
    · exact e
    · exact (Nat.ne_of_lt (increasing l) h.symm).elim
  rw [pair,pair,e] at h
  omega

def number : T → Nat
  | .var i => 3*i
  | .lam t => 3*number t+1
  | .app p q => 3*pair (number p) (number q)+2

def pack : Blocks → Nat
  | [] => 0
  | (p,q) :: l => pair (pair (number p) (number q)) (pack l) + 1

def code (t : T) (F : Blocks) := pair (number t) (pack F)

theorem unique {p q : T} (h : number p = number q) : p = q := by
  induction p generalizing q with
  | var => cases q <;> simp only [number,T.var.injEq] at * <;> omega
  | lam _ ih =>
    cases q <;> simp only [number,T.lam.injEq] at * <;> try omega
    exact ih (by omega)
  | app a b l r =>
    cases q <;> simp only [number,T.app.injEq] at * <;> try omega
    rename_i c d
    have g := inject (show pair (number a) (number b) = pair (number c) (number d) by omega)
    exact ⟨l g.1,r g.2⟩

theorem unpack {F G : Blocks} (h : pack F = pack G) : F = G := by
  induction F generalizing G with
  | nil => cases G with
    | nil => rfl
    | cons e _ => cases e; cases h
  | cons e _ ih =>
    rcases e with ⟨p,q⟩
    cases G with
    | nil => cases h
    | cons e _ =>
      rcases e with ⟨u,v⟩
      have g := inject (Nat.succ.inj h)
      have k := inject g.1
      rw [unique k.1,unique k.2,ih g.2]

def iter : Nat → T
  | 0 => .var 0
  | n+1 => .var 1 ⬝ iter n

def church (n : Nat) := T.lam (.lam (iter n))
def quoteData (t : T) (F : Blocks) := church (code t F)

theorem churchClosed (n : Nat) : (church n).Closed := by
  change (iter n).Scoped 2
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ _ ih => exact ⟨Nat.lt_succ_self _,ih⟩

theorem churchZero : church 0 = zero := rfl

/-- For input x at time k try finite data t,F, each bounded by k. -/
def search (x k : Nat) : Bool :=
  (terms k).any fun t => (lists k).any fun F =>
    decide (code t F = x) && (List.range (k+1)).any (trigger (run quoteData t) F)

theorem searchCode (t : T) (F : Blocks) :
    (∃ k, search (code t F) k = true) ↔ ∃ n, trigger (run quoteData t) F n = true := by
  simp only [search,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨k,v,_,G,_,h,n,_,a⟩
    obtain ⟨l,r⟩ := inject h
    rw [unique l,unpack r] at a
    exact ⟨_,a⟩
  · rintro ⟨n,h⟩
    obtain ⟨i,g⟩ := exhaust t
    obtain ⟨j,l⟩ := allLists F
    exact ⟨max (max i j) n,t,more g (by omega),F,moreLists l (by omega),rfl,n,by omega,h⟩

/-- The external theorem used in the paper is applied only to the partial
    recursive function returning 0 on successful search and undefined otherwise. -/
def Represents (t : T) :=
  t.Closed ∧ ∀ x, Red (t ⬝ church x) (church 0) ↔ ∃ k, search x k = true

theorem reductionFor {t : T} (h : Represents t) (f : Input) :
    Returns (fun p => membership quoteData t f p = true) ∧
    (Recovers (fun p => membership quoteData t f p = true) ↔ TrueRows f) :=
  exactReduction (Q := quoteData) (fun _ => churchClosed _) h.1
    (fun F => (h.2 _).trans (searchCode t F)) f

end TLCA18.Coding
