import OracleHierarchy

/-! Relativized Friedberg–Muchnik construction. The state lists
successful stages only. The four fields of a stage are priority,
witness number, oracle use, and computation certificate. An unused
fifth field repeats every proposal arbitrarily late. -/
namespace TLCA18.History
open Index Oracle

def prio (s : Nat) := L s
def number (s : Nat) := L (R s)
def useAt (s : Nat) := L (R (R s))
def timeAt (s : Nat) := L (R (R (R s)))
def side (p : Nat) := decide (L p = 0)
def value (s : Nat) := pair (prio s) (number s)

def below (i j : Nat) := !(decide (j - i = 0))

@[simp] theorem below_iff {i j} : below i j = true ↔ i < j := by
  simp [below,Nat.sub_eq_zero_iff_le]

def entered (h : List Nat) (b : Bool) (x : Nat) :=
  h.any fun r => decide (side (prio r) = b) && decide (value r = x)

/-- For each earlier action at p require a later, higher-priority injury. -/
def free (h : List Nat) (p : Nat) :=
  h.all fun r => !(decide (prio r = p)) ||
    h.any fun u => below r u && below (prio u) p

/-- Preserve even obsolete higher restraints. There will be only
finitely many of them for each p. -/
def respects (h : List Nat) (p x : Nat) :=
  h.all fun r => !below (prio r) p || below r x

def tape (l h : List Nat) (b : Bool) (k : Nat) :=
  (List.range k).map fun i =>
    if decide (L i = 0) then lookup l (R i) else code (entered h b (R i))

def ready (l h : List Nat) (s : Nat) :=
  let p := prio s
  let x := value s
  free h p && respects h p x &&
    decide (sim (R p) (pair x (code (tape l h (!side p) (useAt s)))) (timeAt s) = 2)

def step (l h : List Nat) (s : Nat) :=
  if ready l h s then s :: h else h

def run (l : List Nat) : Nat → List Nat
  | 0 => []
  | t+1 => step (cut l (useAt t)) (run l t) t

noncomputable def past (B : Pred) : Nat → List Nat
  | 0 => []
  | t+1 => step (prefixOf B (useAt t)) (past B t) t

def acts (B : Pred) (s : Nat) :=
  ready (prefixOf B (useAt s)) (past B s) s = true

def result (B : Pred) (b : Bool) (x : Nat) :=
  ∃ s, acts B s ∧ side (prio s) = b ∧ value s = x

variable {α : Type} [Enc α] {l h : α → List Nat} {b : α → Bool} {x p s : α → Nat}

theorem belowP (u : P x) (v : P p) : P (fun z => below (x z) (p z)) :=
  ((v.minus u).test (P.const 0)).neg

theorem enteredP (u : P h) (v : P b) (w : P x) :
    P (fun z => entered (h z) (b z) (x z)) := by
  unfold entered side value prio number
  apply P.any u
  exact (((P.self.snd.leftN.leftN.test (P.const 0)).test (v.comp P.self.fst))).conj
    ((P.self.snd.leftN.pairing P.self.snd.rightN.leftN).test (w.comp P.self.fst))

theorem freeP (u : P h) (v : P p) : P (fun z => free (h z) (p z)) := by
  unfold free prio
  apply P.all u
  apply P.disj (P.self.snd.leftN.test (v.comp P.self.fst)).neg
  apply P.any (u.comp P.self.fst)
  exact (belowP P.self.fst.snd P.self.snd).conj
    (belowP P.self.snd.leftN (v.comp P.self.fst.fst))

theorem respectsP (u : P h) (v : P p) (w : P x) :
    P (fun z => respects (h z) (p z) (x z)) := by
  unfold respects prio
  apply P.all u
  exact (belowP P.self.snd.leftN (v.comp P.self.fst)).neg.disj
    (belowP P.self.snd (w.comp P.self.fst))

theorem tapeP (a : P l) (u : P h) (v : P b) (w : P x) :
    P (fun z => tape (l z) (h z) (b z) (x z)) := by
  unfold tape
  apply P.map w.range
  exact (P.self.snd.leftN.test (P.const 0)).select
    (lookupP (a.comp P.self.fst) P.self.snd.rightN)
    (enteredP (u.comp P.self.fst) (v.comp P.self.fst) P.self.snd.rightN).encode

theorem stepP (a : P l) (u : P h) (v : P s) :
    P (fun z => step (l z) (h z) (s z)) := by
  have i := v.leftN
  have j := i.pairing v.rightN.leftN
  have t := tapeP a u (i.leftN.test (P.const 0)).neg v.rightN.rightN.leftN
  exact (((freeP u i).conj (respectsP u i j)).conj
    ((programs.simulate i.rightN (j.pairing t.encode) v.rightN.rightN.rightN.leftN).test
      (P.const 2))).select (v.cons u) u

theorem runP : P (fun z : List Nat × Nat => run z.1 z.2) :=
  P.iter (u := run) (s := fun l i h => step (cut l (useAt i)) h i)
    (P.const []) (stepP (cutP P.self.fst P.self.snd.fst.rightN.rightN.leftN)
      P.self.snd.snd P.self.snd.fst) (fun _ _ => rfl)

theorem snd_le (s : Nat) : R s ≤ s := by simpa using (components (L s) (R s)).2
theorem fst_le (s : Nat) : L s ≤ s := by simpa using (components (L s) (R s)).1

theorem use_le (s) : useAt s ≤ s :=
  Nat.le_trans (fst_le _) (Nat.le_trans (snd_le _) (snd_le _))

theorem simulate (B : Pred) {t k} (h : t ≤ k) : run (prefixOf B k) t = past B t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have d := Nat.le_of_succ_le h
    rw [run,past,ih d,cut_prefix (Nat.le_trans (use_le t) d)]

theorem mem {B : Pred} {r s : Nat} : r ∈ past B s ↔ r < s ∧ acts B r := by
  induction s with
  | zero => simp [past]
  | succ s ih =>
    rw [past,step]
    by_cases h : acts B s
    · rw [ite_eq_left (show ready _ _ _ = true from h),List.mem_cons,ih]
      by_cases e : r = s
      · subst r; simp [h]
      · simp [e,show (r < s+1) = (r < s) from propext (by omega)]
    · rw [ite_eq_right (show ¬ ready _ _ _ = true from h),ih]
      by_cases e : r = s
      · subst r; simp [h]
      · rw [show (r < s+1) = (r < s) from propext (by omega)]

theorem entered_iff {B : Pred} {s : Nat} {b x} :
    entered (past B s) b x = true ↔
    ∃ r, (r < s ∧ acts B r) ∧ side (prio r) = b ∧ value r = x := by
  simp only [entered,List.any_eq_true,mem,Bool.and_eq_true,decide_eq_true_eq]

theorem enumerable (B : Pred) (b) : CE B (result B b) := by
  apply ce_iff.mpr
  apply finiteTest (f := fun z => entered (run z.2 z.2.length) b z.1)
    (enteredP (runP.comp (P.self.snd.mk (lengthP P.self.snd))) (P.const b) P.self.fst)
  intro x
  simp only [length_prefix,simulate B (Nat.le_refl _),entered_iff]
  constructor
  · rintro ⟨s,d,a,v⟩; exact ⟨s+1,s,⟨Nat.lt_succ_self _,d⟩,a,v⟩
  · rintro ⟨_,s,⟨_,d⟩,a,v⟩; exact ⟨s,d,a,v⟩

end TLCA18.History
