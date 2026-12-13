import ConsequencesX

/-! A decidable family. Finite queries to membership alone cannot in
    general determine whether the parameter recovers beta conversion. -/
namespace TLCA18.Labels
open Interaction T Universal Classification Finite

variable {f : Nat → Bool} {n : Nat} {p q A B : T}

/-- n vacuous binders over the identity. -/
def numeral (n : Nat) := pad n ident

def index (t : T) := nodes t - nodes ident

theorem measure (n : Nat) : nodes (numeral n) = nodes ident + n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem readIndex (n : Nat) : index (numeral n) = n := by
  rw [index,measure,Nat.add_sub_cancel_left]

theorem numeralNormal (n : Nat) : Normal (numeral n) := by
  induction n with
  | zero => exact .lam (.var _)
  | succ n ih => exact .lam ih

theorem numeralClosed (n : Nat) : (numeral n).Closed :=
  pad_closed (Mode.probes .weak).1 n

/-- Accept every numeral, and accept a numeral paired with twins
    precisely when the corresponding bit is set. -/
def extra (f : Nat → Bool) : T → Bool
  | .lam (.app (.app (.var 0) a) b) =>
    decide (a = numeral (index a)) && f (index a) && accepts id b
  | _ => false

def check (f : Nat → Bool) (t : T) : Bool :=
  decide (t = numeral (index t)) || extra f t

def targets (f : Nat → Bool) (t : T) : Prop := check f t = true

theorem base (f : Nat → Bool) (n : Nat) : targets f (numeral n) := by
  simp [targets,check,readIndex]

theorem enabled (bit : f n = true) (x : twins p) : targets f (pair (numeral n) p) := by
  have e : accepts id p = true := x
  simp [targets,check,pair,extra,readIndex,bit,e]

theorem read (h : targets f p) :
    (∃ n, p = numeral n) ∨ (∃ n t, p = pair (numeral n) t ∧ f n = true ∧ twins t) := by
  simp only [targets,check,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with a | e
  · exact .inl ⟨_,a⟩
  · right
    unfold extra at e
    split at e
    · rename_i a b
      simp at e
      exact ⟨index a,b,by rw [← e.1.1]; rfl,e.1.2,e.2⟩
    · contradiction

theorem closed (h : targets f p) : p.Closed := by
  rcases read h with ⟨n,rfl⟩ | ⟨n,t,rfl,_,x⟩
  · exact numeralClosed _
  · exact pairClosed (numeralClosed _) (closedTargets (.inr x))

theorem returns (f : Nat → Bool) : Returns (targets f) := by
  intro p q x r
  rcases read x with ⟨n,rfl⟩ | ⟨n,t,rfl,b,h⟩
  · rw [(numeralNormal n).rigid r]
    exact ⟨_,.refl,base _ n⟩
  · obtain ⟨_,_,rfl,k,g⟩ := unpair r
    rw [(numeralNormal n).rigid k]
    obtain ⟨_,e,w⟩ := twinCriteria.1 h g
    exact ⟨_,pairRed .refl e,enabled b w⟩

theorem noPair (n : Nat) (a b : T) : pair a b ≠ numeral n := by
  cases n with
  | zero => intro h; cases h
  | succ k => cases k <;> intro h <;> cases h

theorem readPair (h : Reaches (targets f) (pair p (pair A B))) : A ≋ B := by
  obtain ⟨_,r,x⟩ := h
  obtain ⟨_,_,rfl,_,g⟩ := unpair r
  rcases read x with ⟨_,e⟩ | ⟨_,_,e,_,d⟩
  · exact (noPair _ _ _ e).elim
  · cases e
    obtain ⟨_,_,rfl⟩ := shape id d
    obtain ⟨_,_,e,a,b⟩ := unpair g
    cases e
    exact ⟨_,a,b⟩

theorem separates (b : f n = true) : Separates (targets f) := by
  intro A B a _ ne
  have e : Edit A B (pair A A) (pair A B) := .lam (.app (.refl _) (.replace .refl))
  exact .inl ⟨_,_,enabled b (hit id a),.lam (.app (.refl _) e),fun r => ne (readPair r)⟩

theorem normalFailure {X : T → Prop} (h : ∀ t, X t → Normal t) : ¬ Recovers X :=
  boundedFailure (n := 0) (fun t x => .inl (h t x))

/-- An enabled label amounts to an unrestricted twin channel. -/
theorem classifyLabels (f : Nat → Bool) : Recovers (targets f) ↔ ∃ n, f n = true := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro none
    apply normalFailure _ h
    intro t x
    rcases read x with ⟨_,rfl⟩ | ⟨n,_,_,b,_⟩
    · exact numeralNormal _
    · exact (none ⟨n,b⟩).elim
  · rintro ⟨n,b⟩
    exact (classify _).mpr ⟨returns f,separates b⟩

def off : Nat → Bool := fun _ => false
def single (n : Nat) : Nat → Bool := fun i => decide (i = n)

theorem offFails : ¬ Recovers (targets off) := by
  intro h
  obtain ⟨_,b⟩ := (classifyLabels _).mp h
  cases b

theorem onRecovers (n : Nat) : Recovers (targets (single n)) :=
  (classifyLabels _).mpr ⟨n,by simp [single]⟩

theorem invisible {t : T} (small : nodes t ≤ n) : targets (single n) t ↔ targets off t := by
  constructor
  · intro h
    rcases read h with ⟨_,rfl⟩ | ⟨i,_,rfl,b,_⟩
    · exact base _ _
    · have e : i = n := of_decide_eq_true b
      subst i
      simp only [pair,nodes,measure] at small
      omega
  · intro h
    rcases read h with ⟨_,rfl⟩ | ⟨_,_,_,b,_⟩
    · exact base _ _
    · cases b

theorem sizeBound (queries : List T) : ∃ n, ∀ t ∈ queries, nodes t ≤ n := by
  induction queries with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max (nodes a) n,?_⟩
    intro t x
    rcases List.mem_cons.mp x with rfl|m
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (h t m) (Nat.le_max_right _ _)

/-- No finite membership data can certify recovery over arbitrary parameters. -/
theorem failingMatch (X : T → Prop) (queries : List T) :
    ∃ Y : T → Prop, ¬ Recovers Y ∧ ∀ t ∈ queries, Y t ↔ X t := by
  obtain ⟨n,h⟩ := sizeBound queries
  refine ⟨fun t => X t ∧ t ∈ queries, boundedFailure (n := n) ?_,?_⟩
  · exact fun t x => .inr (h t x.2)
  · exact fun t m => ⟨And.left,fun x => ⟨x,m⟩⟩

/-- The *same* failing parameter works against every finite list of queries. -/
theorem finiteQueries (queries : List T) :
    ¬ Recovers (targets off) ∧ ∃ n, Recovers (targets (single n)) ∧
      ∀ t ∈ queries, targets (single n) t ↔ targets off t := by
  obtain ⟨n,h⟩ := sizeBound queries
  exact ⟨offFails,n,onRecovers n,fun t m => invisible (h t m)⟩

/-- A correct Boolean classifier cannot fix its answer on the all-off
    input from any finite transcript, even just among the single-label tests. -/
theorem noFiniteDecision (D : (T → Bool) → Bool)
    (correct : ∀ f, D (check f) = true ↔ Recovers (targets f)) :
    ¬ ∃ L : List T, ∀ n, (∀ t ∈ L, check (single n) t = check off t) →
      D (check (single n)) = D (check off) := by
  rintro ⟨L,locality⟩
  obtain ⟨bad,n,good,same⟩ := finiteQueries L
  have eq := locality n (fun t m => by
    have h := same t m
    unfold targets at h
    exact Bool.eq_iff_iff.mpr h)
  exact bad ((correct _).mp (eq ▸ (correct _).mpr good))

end TLCA18.Labels
