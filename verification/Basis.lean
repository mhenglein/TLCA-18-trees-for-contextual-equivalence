import Diagonal

/-! When does a beta-invariant set have a decidable reachability basis?
    The two directions below transform Boolean programs explicitly. -/
namespace TLCA18.Basis
open Interaction T Diagonal

variable {p q t : T} {n m : Nat} {L U : List T} {X : T → Prop}

def rank : T → Nat
  | .var i => i+1
  | .lam t => rank t+1
  | .app p q => max (rank p) (rank q)+1

theorem fits : p ∈ terms n ↔ rank p ≤ n := by
  induction n generalizing p with
  | zero => cases p <;> simp [terms,rank]
  | succ n ih =>
    rw [terms]
    cases p <;> simp [List.mem_flatMap,List.mem_map,ih,rank] <;> omega

/-- Keep an arbitrary sublist, including possibly the empty list. -/
def choices : List T → List (List T)
  | [] => [[]]
  | a :: l => let c := choices l; c ++ c.map (a :: ·)

theorem choose (l : List T) (P : T → Bool) : l.filter P ∈ choices l := by
  induction l with
  | nil => exact .head _
  | cons a l ih =>
    rw [List.filter_cons,choices]
    split
    · exact List.mem_append_right _ (List.mem_map_of_mem ih)
    · exact List.mem_append_left _ ih

def invariant (L : List T) (allow : T → Bool) :=
  L.all fun p => (Upper.next p).all fun q => !allow q || decide (q ∈ L)

def ClosedGraph (L : List T) := ∀ {p q}, p ∈ L → Beta p q → q ∈ L

theorem invariant_iff {a : T → Bool} :
    invariant L a = true ↔ ∀ {u v}, u ∈ L → Beta u v → a v = true → v ∈ L := by
  simp only [invariant,List.all_eq_true,Upper.step,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq]
  constructor
  · intro h u v g d e
    exact (h _ g _ d).resolve_left (fun w => Bool.false_ne_true (w.symm.trans e))
  · intro h u g v d
    cases e : a v with
    | false => exact .inl rfl
    | true => exact .inr (h g d e)

theorem closed_iff : invariant L (fun _ => true) = true ↔ ClosedGraph L :=
  invariant_iff.trans ⟨fun h _ _ g d => h g d rfl,fun h _ _ g d _ => h g d⟩

theorem stays (h : ClosedGraph L) (a : p ∈ L) (d : Red p q) : q ∈ L := by
  replace d := reduction.mp d
  induction d with
  | refl => exact a
  | step b _ ih => exact ih (h a b)

/-- Finite graph reachability by testing all subsets closed under the
    permitted steps. The start must be in the graph. -/
def via (U : List T) (p q : T) :=
  decide (p ∈ U) && (choices U).all fun l =>
    decide (p ∈ l → invariant l (fun a => decide (a ∈ U)) = true → q ∈ l)

theorem via_iff : via U p q = true ↔ p ∈ U ∧
    ∀ l ∈ choices U, p ∈ l → (∀ {u v}, u ∈ l → Beta u v → v ∈ U → v ∈ l) → q ∈ l := by
  simp only [via,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,invariant_iff]

theorem sound (h : via U p q = true) : Red p q := by
  classical
  obtain ⟨a,g⟩ := via_iff.mp h
  let f (u : T) := decide (Red p u)
  have eq (u) : u ∈ U.filter f ↔ u ∈ U ∧ Red p u := by simp [f]
  exact ((eq q).mp (g _ (choose U f) ((eq p).mpr ⟨a,.refl⟩)
    (fun b d c => (eq _).mpr ⟨c,((eq _).mp b).2.trans d.parallel.red⟩))).2

theorem beginAt (h : p ∈ U) : via U p p = true :=
  via_iff.mpr ⟨h,fun _ _ a _ => a⟩

theorem extend (h : via U p q = true) (d : Beta q t) (g : t ∈ U) :
    via U p t = true := by
  obtain ⟨a,k⟩ := via_iff.mp h
  exact via_iff.mpr ⟨a,fun l b e f => f (k l b e f) d g⟩

theorem pathBound (d : Red p q) :
    ∃ n, ∀ m, n ≤ m → via (terms m) p q = true := by
  replace d := reduction.mp d
  induction d with
  | @refl p => exact ⟨rank p,fun m l => beginAt (fits.mpr l)⟩
  | @step p t q b _ ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨max n (rank p),fun m a => ?_⟩
    obtain ⟨x,y⟩ := via_iff.mp (h m (by omega))
    exact via_iff.mpr ⟨fits.mpr (by omega),fun l g e f => y l g (f e b x) f⟩

/-- Enumerate Y and decide Y on any certified finite closed graph. -/
structure Programs where
  stage : T → Nat → Bool
  finite : T → List T → Bool

def Describes (b : Programs) (Y : T → Prop) :=
  (∀ p, Y p ↔ ∃ i, b.stage p i = true) ∧
  ∀ {p L}, p ∈ L → ClosedGraph L → (Y p ↔ b.finite p L = true)

def pred (x : T → Bool) (p : T) := x p = true

def present (x : T → Bool) : Programs where
  stage p i := (terms i).any (fun q => via (terms i) p q && x q)
  finite p L := L.any (fun q => via L p q && x q)

theorem presentOk (x : T → Bool) : Describes (present x) (Reaches (pred x)) := by
  have hit {p : T} {l : List T} (h : l.any (fun q => via l p q && x q) = true) :
      Reaches (pred x) p := by
    obtain ⟨q,_,k⟩ := List.any_eq_true.mp h
    obtain ⟨g,y⟩ := Bool.and_eq_true_iff.mp k
    exact ⟨q,sound g,y⟩
  constructor
  · intro p
    constructor
    · rintro ⟨q,d,h⟩
      obtain ⟨n,g⟩ := pathBound d
      exact ⟨max n (rank q),List.any_eq_true.mpr ⟨q,fits.mpr (Nat.le_max_right _ _),
        Bool.and_eq_true_iff.mpr ⟨g _ (Nat.le_max_left _ _),h⟩⟩⟩
    · exact fun ⟨_,k⟩ => hit k
  · intro p L a c
    refine ⟨?_,hit⟩
    rintro ⟨q,d,h⟩
    have all {u v} (g : Steps Beta u v) (f : u ∈ L) (k : via L p u = true) :
        via L p v = true := by
      induction g with
      | refl => exact k
      | step t _ ih => exact ih (c f t) (extend k t (c f t))
    exact List.any_eq_true.mpr ⟨q,stays c a d,
      Bool.and_eq_true_iff.mpr ⟨all (reduction.mp d) a (beginAt a),h⟩⟩

def accept (b : Programs) (t : T) : Bool :=
  let n := rank t
  let U := terms n
  (U.any fun p => via U p t && (List.range (n+1)).any (b.stage p)) ||
    (choices U).any fun l => decide (t ∈ l) && invariant l (fun _ => true) && b.finite t l

def Saturated (Y : T → Prop) := ∀ {p q}, Red p q → (Y p ↔ Y q)

variable {Y : T → Prop} {b : Programs}

theorem accepted (d : Describes b Y) (s : Saturated Y) (h : accept b t = true) : Y t := by
  simp only [accept,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    closed_iff] at h
  rcases h with ⟨p,_,v,i,_,a⟩|⟨_,_,⟨u,c⟩,g⟩
  · exact (s (sound v)).mp ((d.1 p).mpr ⟨i,a⟩)
  · exact (d.2 u c).mpr g

/-- If a reduction crosses the numerical threshold, stop at the first
    crossing. The prefix never needs terms larger than that endpoint. -/
theorem crossing (h : Red p q) (g : n ≤ rank q) :
    ∃ t, n ≤ rank t ∧ via (terms (rank t)) p t = true := by
  replace h := reduction.mp h
  induction h with
  | refl => exact ⟨_,g,beginAt (fits.mpr (Nat.le_refl _))⟩
  | @step p r q a _ ih =>
    by_cases c : n ≤ rank p
    · exact ⟨_,c,beginAt (fits.mpr (Nat.le_refl _))⟩
    · obtain ⟨t,l,v⟩ := ih g
      obtain ⟨u,k⟩ := via_iff.mp v
      exact ⟨t,l,via_iff.mpr ⟨fits.mpr (by omega),fun _ f m z => k _ f (z m a u) z⟩⟩

theorem maximum (h : ∀ q, Red p q → rank q ≤ n) :
    ∃ t, Red p t ∧ ∀ q, Red p q → rank q ≤ rank t := by
  induction n with
  | zero => exact ⟨p,.refl,fun q g => Nat.le_trans (h q g) (Nat.zero_le _)⟩
  | succ n ih =>
    by_cases full : ∃ t, Red p t ∧ rank t = n+1
    · obtain ⟨t,g,k⟩ := full
      exact ⟨t,g,fun q e => k.symm ▸ h q e⟩
    · exact ih (fun q e => Nat.le_of_lt_succ
        (Nat.lt_of_le_of_ne (h q e) (fun k => full ⟨q,e,k⟩)))

theorem returns (d : Describes b Y) (s : Saturated Y) (x : Y p) :
    Reaches (pred (accept b)) p := by
  obtain ⟨n,f⟩ := (d.1 p).mp x
  by_cases large : ∃ q, Red p q ∧ n ≤ rank q
  · obtain ⟨_,g,k⟩ := large
    obtain ⟨t,l,v⟩ := crossing g k
    refine ⟨t,sound v,Bool.or_eq_true_iff.mpr (.inl ?_)⟩
    exact List.any_eq_true.mpr ⟨p,(via_iff.mp v).1,Bool.and_eq_true_iff.mpr
      ⟨v,List.any_eq_true.mpr ⟨n,List.mem_range.mpr (Nat.lt_succ_of_le l),f⟩⟩⟩
  · classical
    obtain ⟨t,r,h⟩ := maximum (n := n) (p := p)
      (fun q e => Nat.le_of_lt (Nat.lt_of_not_ge (fun k => large ⟨q,e,k⟩)))
    let P (q : T) := decide (Red p q)
    let L := (terms (rank t)).filter P
    have eq (u : T) : u ∈ L ↔ Red p u := by
      simp only [L,P,List.mem_filter,decide_eq_true_eq,fits]
      exact ⟨And.right,fun g => ⟨h _ g,g⟩⟩
    have c : ClosedGraph L :=
      fun {_ _} a k => (eq _).mpr (((eq _).mp a).trans k.parallel.red)
    have a := (eq t).mpr r
    refine ⟨t,r,Bool.or_eq_true_iff.mpr (.inr ?_)⟩
    exact List.any_eq_true.mpr ⟨L,choose _ P,Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true a,closed_iff.mpr c⟩,
        (d.2 a c).mp ((s r).mp x)⟩⟩

theorem recoverBasis (d : Describes b Y) (s : Saturated Y) :
    Reaches (pred (accept b)) = Y := by
  funext p
  exact propext ⟨fun ⟨_,r,h⟩ => (s r).mpr (accepted d s h),returns d s⟩

/-! A negative control. If Y marks precisely the numeral classes with
    indices in S, any basis decider has to decide S itself. -/
def marked (S : Nat → Prop) (p : T) := ∃ i, S i ∧ p ≋ Labels.numeral i

theorem markedStable (S : Nat → Prop) : Saturated (marked S) := by
  intro p q h
  exact ⟨fun ⟨i,x,g⟩ => ⟨i,x,h.eqv.symm.trans g⟩,fun ⟨i,x,g⟩ => ⟨i,x,h.eqv.trans g⟩⟩

theorem mustDecide {S : Nat → Prop} {x : T → Bool} (eq : Reaches (pred x) = marked S)
    (i : Nat) : S i ↔ x (Labels.numeral i) = true := by
  constructor
  · intro a
    have h : Reaches (pred x) (Labels.numeral i) := by rw [eq]; exact ⟨i,a,.refl _⟩
    obtain ⟨_,r,g⟩ := h
    rw [(Labels.numeralNormal i).rigid r] at g
    exact g
  · intro a
    have h : marked S (Labels.numeral i) := by rw [← eq]; exact ⟨_,.refl,a⟩
    obtain ⟨j,g,_,l,r⟩ := h
    have k := (Labels.numeralNormal i).rigid l
    have m := (Labels.numeralNormal j).rigid r
    have e : i = j := by simpa [Labels.readIndex] using congrArg Labels.index (k.symm.trans m)
    exact e.symm ▸ g

end TLCA18.Basis
