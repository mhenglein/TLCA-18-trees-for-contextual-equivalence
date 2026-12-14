import WitnessCost
import UniqueRows

/-! Computability of total functions via their single-valued graphs.
The jump is used to detect an empty search over H-computations. -/
namespace TLCA18.Witness
open Index Oracle Divergent

def Calc {α β : Type} [Enc α] [Enc β] (f : α → β) :=
  Semi second (fun x : α × β => f x.1 = x.2)

variable {α β γ : Type} [Enc α] [Enc β] [Enc γ] {f : α → β} {g : α → γ}

theorem primitive (a : P f) : Calc f := by
  apply (basic ((a.comp P.self.fst).encode.test P.self.snd.encode)).congr
  intro z
  simp only [decide_eq_true_eq]
  exact ⟨Enc.inj,congrArg code⟩

theorem Calc.comp [Full β] {k : β → γ} (a : Calc k) (h : Calc f) :
    Calc (fun x => k (f x)) := by
  apply (someCode (r := fun (x : α × γ) y => f x.1 = y ∧ k y = x.2)
    ((Semi.comp h (P.self.fst.fst.mk P.self.snd)).and
      (Semi.comp a (P.self.snd.mk P.self.fst.snd)))).congr
  intro z
  simp

theorem Calc.both (a : Calc f) (h : Calc g) : Calc (fun x => (f x,g x)) := by
  have l := Semi.comp a ((P.self (α := α × β × γ)).fst.mk P.self.snd.fst)
  have r := Semi.comp h ((P.self (α := α × β × γ)).fst.mk P.self.snd.snd)
  exact (l.and r).congr fun z => by simp [Prod.ext_iff]

theorem Calc.bind [Full β] (a : Calc f) {k : α → β → γ}
    (h : Calc (fun x : α × β => k x.1 x.2)) : Calc (fun x => k x (f x)) := by
  apply (someCode (r := fun (x : α × γ) y => f x.1 = y ∧ k x.1 y = x.2)
    ((Semi.comp a (P.self.fst.fst.mk P.self.snd)).and
      (Semi.comp h ((P.self.fst.fst.mk P.self.snd).mk P.self.fst.snd)))).congr
  intro z
  simp

theorem calcCases {t : α → β} {q : α → Prop} [DecidablePred q]
    (h : Semi second q) (v : Semi second (fun x => ¬ q x))
    (a : Calc f) (b : Calc t) : Calc (fun x => if q x then f x else t x) := by
  apply (((h.comp P.self.fst).and a).or ((v.comp P.self.fst).and b)).congr
  intro z
  by_cases k : q z.1 <;> simp [k]

theorem calcIf {t : α → β} {q : α → Prop} [DecidablePred q] (h : Testable q)
    (a : Calc f) (b : Calc t) : Calc (fun x => if q x then f x else t x) :=
  calcCases h.semi h.neg.semi a b

theorem isEq [DecidableEq β] {t : α → β} (a : P f) (b : P t) :
    Testable (fun x => f x = t x) := verified (a.test b) (by simp)

theorem pickCost [Full α] [Full β] {q : α → β → Prop}
    (h : Semi first (fun z : α × β => q z.1 z.2)) :
    Calc (fun x => pick (q x)) := by
  have empty := refuse (someCode (r := q) h)
  have nil : Semi second (fun z : α × Nat => z.2 = 0 ∧ ¬ ∃ y, q z.1 y) :=
    (isEq P.self.snd (P.const 0)).semi.and (empty.comp P.self.fst)
  have test : Semi first (fun z : α × Nat => q z.1 (read z.2)) :=
    h.comp (P.self.fst.mk P.self.snd.decode)
  have earlier : Semi second (fun z : (α × Nat) × Nat =>
      ∀ j, j < z.2 → ¬ q z.1.1 (read j)) :=
    bounded (q := fun (z : (α × Nat) × Nat) j => ¬ q z.1.1 (read j)) P.self.snd
      ((refuse test).comp (P.self.fst.fst.fst.mk P.self.snd))
  have some := project (q := fun (z : α × Nat) i =>
      z.2 = i+1 ∧ q z.1 (read i) ∧ ∀ j, j < i → ¬ q z.1 (read j))
    ((isEq P.self.fst.snd (P.self.snd.plus (P.const 1))).semi.and
      (((liftSemi test).comp (P.self.fst.fst.mk P.self.snd)).and earlier))
  exact (nil.or some).congr (fun _ => picked_iff _)

theorem seenCost {t e z : α → Nat} (a : P t) (b : P e) (c : P z)
    {f g : α → β} (x : Calc f) (y : Calc g) :
    Calc (fun i => if seen (t i) (e i) (z i) then f i else g i) := by
  have d := UniqueRows.stageDecision (searchP universalP) second
  have k := (b.pairing c).pairing a
  apply calcCases _ _ x y
  · apply ((ce_iff.mp d.1).comp k).congr
    intro i
    simp [seen,UniqueRows.atStage]
  · apply ((ce_iff.mp d.2).comp k).congr
    intro i
    simp [seen,UniqueRows.atStage,neg]

theorem chosenP [Full β] {n : α → Nat} (a : P n) : P (fun x => (chosen (n x) : β)) :=
  (a.minus (P.const 1)).decode

theorem taskP {p : α → Nat} (a : P p) : P (fun x => task (p x)) :=
  a.leftN.decode

theorem reserveP {c : α → Box} (a : P c) : P (fun x => reserve (c x)) :=
  (a.fst.plus (P.const 1)).mk a.snd

theorem editP {c : α → Box} {r : α → Nat} {w : α → Word} (a : P c) (h : P r) (b : P w) :
    P (fun x => edit (c x) (r x) (w x)) := a.fst.mk (setRowP a.snd h b)

theorem fireP {p : α → Nat} {v : α → Reg} {c : α → Box} (a : P p) (b : P v) (h : P c) :
    P (fun x => fire (p x) (v x) (c x)) := (a.plus (P.const 1)).mk (b.mk h)

theorem slotP {s : α → State} {p : α → Nat} (u : P s) (v : P p) :
    P (fun x => slot (s x) (p x)) := (lookupP u.snd v).decode

theorem baseP {p : α → Nat} (a : P p) : P (fun x => base (p x)) :=
  a.leftN.pairing (P.const 0)

end TLCA18.Witness
