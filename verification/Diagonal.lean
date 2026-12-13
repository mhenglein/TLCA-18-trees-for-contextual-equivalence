import Levels
import Upper

/-! Finite derivations and the self-application argument for the tests in
    Levels. The only external effectiveness step is representing one
    semidecision procedure by a closed lambda term on quoted inputs. -/
namespace TLCA18.Diagonal
open Interaction T Levels Classification

abbrev Eqn := T × T
abbrev Blocks := List Eqn
abbrev Code := Blocks → T
abbrev zero := Labels.numeral 1

def terms : Nat → List T
  | 0 => []
  | n+1 =>
    let l := terms n
    .var n :: (l ++ l.map T.lam ++ l.flatMap fun p => l.map (p ⬝ ·))

def pairs (n : Nat) : Blocks :=
  (terms n).flatMap fun p => (terms n).map (p, ·)

def lists : Nat → List Blocks
  | 0 => [[]]
  | n+1 =>
    let l := lists n
    l ++ (pairs n).flatMap fun e => l.map (e :: ·)

variable {p q r u v : T} {e : Eqn} {F : Blocks} {n m : Nat} {b : Code}

theorem more (h : p ∈ terms n) (l : n ≤ m) : p ∈ terms m := by
  induction l with
  | refl => exact h
  | step _ ih =>
    rw [terms]
    exact List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ ih))

theorem exhaust (p : T) : ∃ n, p ∈ terms n := by
  induction p with
  | var i => exact ⟨i+1,by rw [terms]; exact .head _⟩
  | lam _ ih =>
    obtain ⟨n,h⟩ := ih
    exact ⟨n+1,by rw [terms]; simp [List.mem_map,h]⟩
  | app _ _ l r =>
    obtain ⟨n,h⟩ := l
    obtain ⟨m,g⟩ := r
    refine ⟨max n m + 1,?_⟩
    rw [terms]
    simp [List.mem_flatMap,List.mem_map,more h (Nat.le_max_left n m),more g (Nat.le_max_right n m)]

theorem inPairs : e ∈ pairs n ↔ e.1 ∈ terms n ∧ e.2 ∈ terms n := by
  cases e
  simp [pairs,List.mem_flatMap,List.mem_map]

theorem morePairs (h : e ∈ pairs n) (l : n ≤ m) : e ∈ pairs m :=
  inPairs.mpr ⟨more (inPairs.mp h).1 l,more (inPairs.mp h).2 l⟩

theorem allPairs (e : Eqn) : ∃ n, e ∈ pairs n := by
  obtain ⟨n,h⟩ := exhaust e.1
  obtain ⟨m,g⟩ := exhaust e.2
  exact ⟨max n m,inPairs.mpr ⟨more h (Nat.le_max_left _ _),more g (Nat.le_max_right _ _)⟩⟩

theorem moreLists (h : F ∈ lists n) (l : n ≤ m) : F ∈ lists m := by
  induction l with
  | refl => exact h
  | step _ ih => rw [lists]; exact List.mem_append_left _ ih

theorem allLists (F : Blocks) : ∃ n, F ∈ lists n := by
  induction F with
  | nil => exact ⟨0,by simp [lists]⟩
  | cons e _ ih =>
    obtain ⟨n,h⟩ := allPairs e
    obtain ⟨m,g⟩ := ih
    refine ⟨max n m + 1,?_⟩
    rw [lists]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨e,morePairs h (Nat.le_max_left _ _),List.mem_map_of_mem (moreLists g (Nat.le_max_right _ _))⟩)

/-- At each stage, keep old conclusions and use one inference on old
    conclusions or on new finite data. If the designated equation is
    proved, allow every equation at later stages. -/
def facts (b : Code) (e : Eqn) : Nat → Blocks
  | 0 => []
  | n+1 =>
    let h := facts b e n
    h ++
      (terms n).map (fun a => (a,a)) ++
      (terms n).flatMap (fun a => (Upper.next a).map (a, ·)) ++
      h.map Prod.swap ++
      h.flatMap (fun a => (h.filter fun c => a.2 == c.1).map (fun c => (a.1,c.2))) ++
      h.map (fun a => (.lam a.1,.lam a.2)) ++
      h.flatMap (fun a => h.map (fun c => (a.1 ⬝ c.1,a.2 ⬝ c.2))) ++
      ((lists n).filter fun l => decide (e ∈ l)).map (fun l => (loop ⬝ zero,loop ⬝ b l)) ++
      (if e ∈ h then pairs n else [])

def Proves (b : Code) (e : Eqn) (p q : T) := ∃ n, (p,q) ∈ facts b e n

theorem stage : (p,q) ∈ facts b e (n+1) ↔
    (p,q) ∈ facts b e n ∨
    (p ∈ terms n ∧ p = q) ∨
    (p ∈ terms n ∧ Beta p q) ∨
    (q,p) ∈ facts b e n ∨
    (∃ r, (p,r) ∈ facts b e n ∧ (r,q) ∈ facts b e n) ∨
    (∃ a c, (a,c) ∈ facts b e n ∧ p = .lam a ∧ q = .lam c) ∨
    (∃ a c u v, (a,c) ∈ facts b e n ∧ (u,v) ∈ facts b e n ∧ p = a ⬝ u ∧ q = c ⬝ v) ∨
    (∃ l, l ∈ lists n ∧ e ∈ l ∧ p = loop ⬝ zero ∧ q = loop ⬝ b l) ∨
    (e ∈ facts b e n ∧ (p,q) ∈ pairs n) := by
  rw [facts]
  simp only [List.mem_append,or_assoc]
  refine or_congr Iff.rfl (or_congr ?_ (or_congr ?_ (or_congr ?_
    (or_congr ?_ (or_congr ?_ (or_congr ?_ (or_congr ?_ ?_)))))))
  · simp [List.mem_map, and_comm, and_assoc]
  · simp [List.mem_flatMap,List.mem_map,Upper.step]
  · simp [List.mem_map,Prod.exists]
    exact ⟨fun ⟨_,_,h,rfl,rfl⟩ => h,fun h => ⟨_,_,h,rfl,rfl⟩⟩
  · simp [List.mem_flatMap,List.mem_map,List.mem_filter,Prod.exists]
    exact ⟨fun ⟨_,_,h,g,rfl⟩ => ⟨_,h,g⟩,fun ⟨_,h,g⟩ => ⟨_,_,h,g,rfl⟩⟩
  · simp [List.mem_map,Prod.exists,eq_comm]
  · simp only [List.mem_flatMap,List.mem_map,Prod.exists,Prod.mk.injEq]
    constructor
    · rintro ⟨a,c,g,u,v,h,rfl,rfl⟩
      exact ⟨a,c,u,v,g,h,rfl,rfl⟩
    · rintro ⟨a,c,u,v,g,h,rfl,rfl⟩
      exact ⟨a,c,g,u,v,h,rfl,rfl⟩
  · simp only [List.mem_filter,List.mem_map,decide_eq_true_eq,Prod.mk.injEq]
    constructor
    · rintro ⟨l,⟨g,h⟩,rfl,rfl⟩
      exact ⟨l,g,h,rfl,rfl⟩
    · rintro ⟨l,g,h,rfl,rfl⟩
      exact ⟨l,⟨g,h⟩,rfl,rfl⟩
  · split <;> simp_all

theorem later (h : (p,q) ∈ facts b e n) (l : n ≤ m) : (p,q) ∈ facts b e m := by
  induction l with
  | refl => exact h
  | step _ ih => exact stage.mpr (.inl ih)

theorem together (h : Proves b e p q) (g : Proves b e u v) :
    ∃ n, (p,q) ∈ facts b e n ∧ (u,v) ∈ facts b e n := by
  obtain ⟨n,h⟩ := h
  obtain ⟨m,g⟩ := g
  exact ⟨max n m,later h (Nat.le_max_left _ _),later g (Nat.le_max_right _ _)⟩

theorem rev (h : Proves b e p q) : Proves b e q p := by
  obtain ⟨n,h⟩ := h
  exact ⟨n+1,stage.mpr (by right; right; right; left; exact h)⟩

theorem chain (h : Proves b e p q) (g : Proves b e q r) : Proves b e p r := by
  obtain ⟨n,h,g⟩ := together h g
  refine ⟨n+1,stage.mpr ?_⟩
  iterate 4 right
  exact .inl ⟨_,h,g⟩

theorem under (h : Proves b e p q) : Proves b e (.lam p) (.lam q) := by
  obtain ⟨n,h⟩ := h
  refine ⟨n+1,stage.mpr ?_⟩
  iterate 5 right
  exact .inl ⟨_,_,h,rfl,rfl⟩

theorem applyBoth (h : Proves b e p q) (g : Proves b e u v) :
    Proves b e (p ⬝ u) (q ⬝ v) := by
  obtain ⟨n,h,g⟩ := together h g
  refine ⟨n+1,stage.mpr ?_⟩
  iterate 6 right
  exact .inl ⟨_,_,_,_,h,g,rfl,rfl⟩

theorem ofRed (r : Red p q) : Proves b e p q := by
  replace r := reduction.mp r
  induction r with
  | @refl p =>
    obtain ⟨n,h⟩ := exhaust p
    exact ⟨n+1,stage.mpr (.inr (.inl ⟨h,rfl⟩))⟩
  | @step p _ _ s _ ih =>
    obtain ⟨n,h⟩ := exhaust p
    exact chain ⟨n+1,stage.mpr (.inr (.inr (.inl ⟨h,s⟩)))⟩ ih

theorem beta (h : p ≋ q) : Proves b e p q := by
  obtain ⟨_,a,c⟩ := h
  exact chain (ofRed a) (rev (ofRed c))

theorem extra (h : e ∈ F) : Proves b e (loop ⬝ zero) (loop ⬝ b F) := by
  obtain ⟨n,g⟩ := allLists F
  refine ⟨n+1,stage.mpr ?_⟩
  iterate 7 right
  exact .inl ⟨_,g,h,rfl,rfl⟩

theorem all (h : e.1 ≋ e.2) : Proves b e p q := by
  obtain ⟨n,g⟩ := (beta h : Proves b e _ _)
  obtain ⟨m,v⟩ := allPairs (p,q)
  refine ⟨max n m + 1,stage.mpr ?_⟩
  iterate 8 right
  exact ⟨later g (Nat.le_max_left _ _),morePairs v (Nat.le_max_right _ _)⟩

/-- Uniform semidecision on the finite list F. -/
def trigger (b : Code) (F : Blocks) (n : Nat) :=
  F.any fun e => decide (e ∈ facts b e n)

def Signals (b : Code) := ∀ F, b F ≋ zero ↔ ∃ n, trigger b F n = true

theorem signal (s : Signals b) : b F ≋ zero ↔ ∃ e ∈ F, Proves b e e.1 e.2 := by
  rw [s]
  simp only [trigger,List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨_,e,h,g⟩ => ⟨e,h,_,g⟩,fun ⟨e,h,_,g⟩ => ⟨_,e,h,g⟩⟩

/-- If a test proves its own equation, all generators available to it are
    trivial. Even the explosion rule cannot create the first such proof. -/
theorem protect (s : Signals b) (hit : Proves b e e.1 e.2) : e.1 ≋ e.2 := by
  apply Classical.byContradiction
  intro ne
  have sound : ∀ n, ∀ {p q}, (p,q) ∈ facts b e n → p ≋ q := by
    intro n
    induction n with
    | zero => simp [facts]
    | succ n ih =>
      intro p q h
      rcases stage.mp h with h|⟨_,rfl⟩|⟨_,r⟩|h|⟨_,a,c⟩|⟨_,_,a,rfl,rfl⟩|
        ⟨_,_,_,_,a,c,rfl,rfl⟩|⟨l,_,g,rfl,rfl⟩|⟨a,_⟩
      · exact ih h
      · exact .refl _
      · exact r.parallel.red.eqv
      · exact (ih h).symm
      · exact (ih a).trans (ih c)
      · exact (ih a).lam
      · exact (ih a).app (ih c)
      · exact ((signal s).mpr ⟨e,g,hit⟩).symm.right _
      · exact (ne (ih a)).elim
  obtain ⟨_,g⟩ := hit
  exact ne (sound _ g)

def out (b : Code) (i : Nat) (p q : T) (n : Nat) :=
  (pairs i).all fun e => decide ((p,q) ∈ facts b e n)

def rel (b : Code) (i : Nat) (p q : T) :=
  ∀ e ∈ pairs i, Proves b e p q

theorem gather (h : ∀ e ∈ F, Proves b e p q) :
    ∃ n, ∀ e ∈ F, (p,q) ∈ facts b e n := by
  induction F with
  | nil => exact ⟨0,by simp⟩
  | cons e _ ih =>
    obtain ⟨n,g⟩ := h e (.head _)
    obtain ⟨m,t⟩ := ih (fun _ a => h _ (List.mem_cons_of_mem _ a))
    refine ⟨max n m,fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl|k
    · exact later g (Nat.le_max_left _ _)
    · exact later (t _ k) (Nat.le_max_right _ _)

theorem reads : rel b n p q ↔ ∃ k, out b n p q k = true := by
  simp only [out,List.all_eq_true,decide_eq_true_eq]
  exact ⟨gather,fun ⟨_,h⟩ _ g => ⟨_,h _ g⟩⟩

theorem detects (s : Signals b) (ne : ¬ (p ≋ q)) : ∃ i, ¬ rel b i p q := by
  obtain ⟨i,h⟩ := allPairs (p,q)
  exact ⟨i,fun k => ne (protect s (k _ h))⟩

/-- The finite choice below witnesses failure of separation. Membership
    in the target never has to compute this choice. -/
theorem misses (s : Signals b) (c : ∀ l, (b l).Closed) (n : Nat) :
    ∃ A B : T, A.Closed ∧ B.Closed ∧ ¬ (A ≋ B) ∧
      ∀ i, i < n → rel b i (loop ⬝ A) (loop ⬝ B) := by
  classical
  let l := (pairs n).filter fun a => decide (¬ (a.1 ≋ a.2))
  refine ⟨zero,b l,Labels.numeralClosed _,c _,?_,?_⟩
  · intro h
    obtain ⟨e,g,k⟩ := (signal s).mp h.symm
    exact of_decide_eq_true (List.mem_filter.mp g).2 (protect s k)
  · intro i m e g
    by_cases a : e.1 ≋ e.2
    · exact all a
    · exact extra (List.mem_filter.mpr ⟨morePairs g (Nat.le_of_lt m),decide_eq_true a⟩)

def tests (s : Signals b) (c : ∀ F, (b F).Closed) : Tests where
  out := out b
  rel := rel b
  reads := reads
  beta h _ _ := beta h
  sym h _ g := rev (h _ g)
  chain h k _ g := chain (h _ g) (k _ g)
  lam h _ g := under (h _ g)
  app h k _ g := applyBoth (h _ g) (k _ g)
  detect := detects s
  miss := misses s c

/-- Self-application to data. For a fixed effective quotation Q, the
    predicate on the right of Realizes is uniformly semidecidable in t,F.
    It involves no semantic predicate on lambda terms. -/
abbrev Quote := T → Blocks → T
def run (Q : Quote) (t : T) (F : Blocks) := t ⬝ Q t F
def Realizes (Q : Quote) (t : T) :=
  ∀ F, Red (run Q t F) zero ↔ ∃ n, trigger (run Q t) F n = true

def membership (Q : Quote) (t : T) (f : Input) :=
  Levels.check (out (run Q t)) f

theorem exactReduction {Q : Quote} {t : T}
    (quoted : ∀ l, (Q t l).Closed) (closed : t.Closed) (h : Realizes Q t) (f : Input) :
    Returns (fun p => membership Q t f p = true) ∧
    (Recovers (fun p => membership Q t f p = true) ↔ TrueRows f) := by
  have s : Signals (run Q t) := fun l => (Labels.numeralNormal 1).target.trans (h l)
  let d := tests s (fun l => closed.app (quoted l))
  exact ⟨returning d f,lower d f⟩

end TLCA18.Diagonal
