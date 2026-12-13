import GenericWords

/-! Certify each stage using the jump, including the case when no
extension exists. A finite history suffices for either answer. -/
namespace TLCA18.Generic
open Index Oracle Divergent

variable {α : Type} [Enc α] {B : Pred} {e i : α → Nat} {w : α → Word}

theorem acceptCost (B : Pred) (a : P e) (b : P i) :
    Semi B (fun x => accept B (e x) (i x)) := by
  apply ((ce_iff.mp (jumpCE B)).comp (a.pairing b)).congr
  simp [jump]

theorem tryCost (B : Pred) (a : P e) (b : P w) (c : P i) :
    Semi B (fun x => Try B (e x) (w x) (i x)) :=
  acceptCost B a (b.append c.decode).encode

theorem selectedCost (B : Pred) :
    Semi (jump B) (fun z : (Nat × Word) × Nat => Selected B z.1.1 z.1.2 z.2) := by
  have u : Semi B (fun z : (Nat × Word) × Nat => Try B z.1.1 z.1.2 z.2) :=
    tryCost B P.self.fst.fst P.self.fst.snd P.self.snd
  have v := refuse (project (q := fun z : Nat × Word => Try B z.1 z.2) u)
  have t : Semi (jump B) (fun z : (Nat × Word) × Nat =>
      ∀ j, j < z.2 → ¬ Try B z.1.1 z.1.2 j) :=
    bounded (q := fun (z : (Nat × Word) × Nat) j => ¬ Try B z.1.1 z.1.2 j) P.self.snd
      ((refuse u).comp (P.self.fst.fst.mk P.self.snd))
  have r := (basic (B := jump B)
    ((P.self (α := (Nat × Word) × Nat)).snd.test (P.const 0))).congr
    (U := fun z => z.2 = 0) (fun _ => by simp)
  exact ((v.comp P.self.fst).and r).or ((liftSemi u).and t)

theorem finishCost (B : Pred) :
    Semi (jump B) (fun z : (Nat × Word) × Word => finish B z.1.1 z.1.2 = z.2) := by
  have c : Semi B (fun z : (Nat × Word) × Word => accept B z.1.1 z.1.2.length) :=
    acceptCost B P.self.fst.fst (lengthP P.self.fst.snd)
  have test (i : Nat) : Semi (jump B) (fun z : (Nat × Word) × Word => z.1.2 ++ [i] = z.2) :=
    (basic ((P.self.fst.snd.append (P.const [i])).test P.self.snd)).congr (fun _ => by simp)
  apply (((liftSemi c).and (test 0)).or ((refuse c).and (test 1))).congr
  intro z
  by_cases h : accept B z.1.1 z.1.2.length
  · simp [finish,h,(Degree.bit_false False).mpr (by simp),show code false = 0 from rfl]
  · simp [finish,h,(Degree.bit_true True).mpr trivial,show code true = 1 from rfl]

theorem stepCost (B : Pred) :
    Semi (jump B) (fun z : (Nat × Word) × Word => finish B z.1.1 (meet B z.1.1 z.1.2) = z.2) := by
  let f := fun (z : (Nat × Word) × Word) i => Selected B z.1.1 z.1.2 i ∧
    finish B z.1.1 (z.1.2 ++ (read i : Word)) = z.2
  have g : Semi (jump B) (fun z : ((Nat × Word) × Word) × Nat => f z.1 z.2) :=
    ((selectedCost B).comp (P.self.fst.fst.mk P.self.snd)).and
      ((finishCost B).comp ((P.self.fst.fst.fst.mk
        (P.self.fst.fst.snd.append P.self.snd.decode)).mk P.self.fst.snd))
  apply (project (q := f) g).congr
  intro z
  constructor
  · rintro ⟨i,t,r⟩
    rwa [unique t (selected B z.1.1 z.1.2)] at r
  · exact fun h => ⟨_,selected _ _ _,h⟩

def entry (l : Word) (s : Nat) := (read (lookup l s) : Word)

def Chain (B : Pred) (n : Nat) (l : Word) :=
  entry l 0 = [] ∧ ∀ s, s < n →
    finish B s (meet B s (entry l s)) = entry l (s+1)

theorem chainCost (B : Pred) : Semi (jump B) (fun z : Nat × Word => Chain B z.1 z.2) := by
  apply Semi.and
  · exact (basic ((lookupP P.self.snd (P.const 0)).decode.test (P.const ([] : Word)))).congr
      (fun _ => by simp [entry])
  · apply bounded (q := fun (z : Nat × Word) s =>
      finish B s (meet B s (entry z.2 s)) = entry z.2 (s+1)) P.self.fst
    exact (stepCost B).comp ((P.self.snd.mk (lookupP P.self.fst.snd P.self.snd).decode).mk
      (lookupP P.self.fst.snd (P.self.snd.plus (P.const 1))).decode)

theorem chainExact (B : Pred) (n : Nat) (u : Word) :
    word B n = u ↔ ∃ l, Chain B n l ∧ entry l n = u := by
  constructor
  · rintro rfl
    let l := (List.range (n+1)).map (fun s => code (word B s))
    have g (s : Nat) (d : s ≤ n) : entry l s = word B s := by
      simp [l,entry,lookup,List.getElem?_range (Nat.lt_succ_of_le d)]
    refine ⟨l,⟨g 0 (Nat.zero_le _),fun s d => ?_⟩,g n (Nat.le_refl _)⟩
    rw [g s (by omega),g (s+1) d,word]
  · rintro ⟨l,⟨h,f⟩,rfl⟩
    have go (k : Nat) (d : k ≤ n) : word B k = entry l k := by
      induction k with
      | zero => exact h.symm
      | succ k ih => rw [word,ih (by omega),f k d]
    exact go n (Nat.le_refl _)

theorem wordCost (B : Pred) : Semi (jump B) (fun z : Nat × Word => word B z.1 = z.2) := by
  apply Semi.congr _ (fun z : Nat × Word => (chainExact B z.1 z.2).symm)
  apply someCode (r := fun (z : Nat × Word) l => Chain B z.1 l ∧ entry l z.1 = z.2)
  exact ((chainCost B).comp (P.self.fst.fst.mk P.self.snd)).and
    ((basic ((lookupP P.self.snd P.self.fst.fst).decode.test P.self.fst.snd)).congr
      (fun _ => by simp [entry]))

theorem upper (B : Pred) : Reduces (branch B) (jump B) := by
  let test := fun z : Nat × Word => decide (lookup z.2 z.1 = 1)
  have f : P test := (lookupP P.self.snd P.self.fst).test (P.const 1)
  have g : Semi (jump B) (fun z : Nat × Word => word B (z.1+1) = z.2) :=
    (wordCost B).comp ((P.self.fst.plus (P.const 1)).mk P.self.snd)
  have u (i) : branch B i ↔ test (i,word B (i+1)) = true := by
    simpa only [test,decide_eq_true_eq] using fixed B (grows B (i+1))
  constructor
  · apply ce_iff.mpr
    apply (someCode (r := fun i w => word B (i+1) = w ∧ test (i,w) = true)
      (g.and (basic f))).congr
    exact fun i => by simp [u]
  · apply ce_iff.mpr
    apply (someCode (r := fun i w => word B (i+1) = w ∧ (!test (i,w)) = true)
      (g.and (basic f.neg))).congr
    exact fun i => by simp [neg,u]

end TLCA18.Generic
