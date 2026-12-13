import OracleStage

/-! Replacing an oracle by a decision procedure for it, including
negative replies. The join uses the first projection as a tag. -/
namespace TLCA18.Oracle
open Index

variable {α : Type} [Enc α] {A B D : Pred} {Q : α → Prop}

theorem reply {b : Bool} {a : Nat} (d : a = code b) :
    (b = true ∧ a = 1) ∨ (¬ b = true ∧ a = 0) := by
  subst a
  cases b <;> simp <;> rfl

theorem correct {A : Pred} {l : List Nat} :
    (∀ i, i < l.length →
      (A i ∧ lookup l i = 1) ∨ (¬ A i ∧ lookup l i = 0)) ↔
    l = prefixOf A l.length := by
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro i g v
    have b := lookup_prefix (B := A) g
    have f : lookup l i = code (Degree.bit (A i)) := by
      rcases h i g with ⟨p,u⟩|⟨p,u⟩
      · rw [u,(Degree.bit_true _).mpr p]; rfl
      · rw [u,(Degree.bit_false _).mpr p]; rfl
    simpa only [lookup,List.getElem?_eq_getElem g,List.getElem?_eq_getElem v,
      Option.getD_some] using f.trans b.symm
  · intro h i d
    have v : lookup l i = code (Degree.bit (A i)) :=
      (congrArg (fun t => lookup t i) h).trans (lookup_prefix d)
    simpa only [Degree.bit_true] using reply v

theorem answers (r : Reduces A B) :
    Semi B (fun l : List Nat => l = prefixOf A l.length) := by
  let f := fun p : List Nat × Nat => lookup p.1 p.2
  have k : P f := lookupP P.self.fst P.self.snd
  have d := (((ce_iff.mp r.1).comp (P.self.snd : P (fun x : List Nat × Nat => x.2))).and
    (basic (B := B) (k.test (P.const 1)))).or
      (((ce_iff.mp r.2).comp P.self.snd).and (basic (k.test (P.const 0))))
  apply (bounded (n := List.length) (q := fun l i =>
    (A i ∧ lookup l i = 1) ∨ (¬ A i ∧ lookup l i = 0)) (lengthP P.self) ?_).congr
  · exact fun _ => correct
  · simpa only [f,decide_eq_true_eq,neg] using d

theorem Semi.change (h : Semi A Q) (r : Reduces A B) : Semi B Q := by
  obtain ⟨f,a,b,c⟩ := h
  have ans : Semi B (fun z : α × Nat =>
      (read z.2 : List Nat) = prefixOf A (read z.2 : List Nat).length) :=
    (answers r).comp P.self.snd.decode
  apply (project (q := fun x l =>
    (read l : List Nat) = prefixOf A (read l : List Nat).length ∧
      f (x,read l) = true) (ans.and (basic (a.comp (P.self.fst.mk P.self.snd.decode))))).congr
  intro x
  constructor
  · rintro ⟨l,e,v⟩
    rw [e] at v
    exact b x _ v
  · intro v
    obtain ⟨k,d⟩ := c x v
    exact ⟨code (prefixOf A k),by simp [d k (Nat.le_refl _)]⟩

theorem CE.change (h : CE A D) (r : Reduces A B) : CE B D :=
  ce_iff.mpr ((ce_iff.mp h).change r)

theorem Reduces.trans (h : Reduces A B) (r : Reduces B D) : Reduces A D :=
  ⟨h.1.change r,h.2.change r⟩

theorem query (B : Pred) (n : Nat) :
    Semi B (fun i => code (Degree.bit (B i)) = n) := by
  apply finiteTest (f := fun p =>
    !(decide (p.2.length - p.1 = 0)) && decide (lookup p.2 p.1 = n))
  · numeric [lengthP,lookupP]
  intro i
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    decide_eq_true_eq,length_prefix]
  constructor
  · intro h; exact ⟨i+1,by omega,by rwa [lookup_prefix (Nat.lt_succ_self _)]⟩
  · rintro ⟨k,h,d⟩
    rwa [lookup_prefix (show i < k by omega)] at d

theorem Reduces.refl (B : Pred) : Reduces B B :=
  ⟨ce_iff.mpr ((query B 1).congr fun i => by simp [codeBit]),
   ce_iff.mpr ((query B 0).congr fun i => by simp [codeNot,neg])⟩

theorem Reduces.flip (h : Reduces A B) : Reduces (neg A) B :=
  ⟨h.2,by rw [show neg (neg A) = A by funext n; simp [neg]]; exact h.1⟩

theorem Reduces.pre {f : Nat → Nat} (h : Reduces A B) (g : P f)
    (d : ∀ n, D n ↔ A (f n)) : Reduces D B :=
  ⟨ce_iff.mpr (((ce_iff.mp h.1).comp g).congr fun x => (d x).symm),
   ce_iff.mpr (((ce_iff.mp h.2).comp g).congr fun x => not_congr (d x).symm)⟩

theorem leftJoin (A D : Pred) : Reduces A (plus A D) :=
  (Reduces.refl _).pre ((P.const 0).pairing P.self) (by simp [plus])

theorem rightJoin (A D : Pred) : Reduces D (plus A D) :=
  (Reduces.refl _).pre ((P.const 1).pairing P.self) (by simp [plus])

theorem CE.combine (a : CE B A) (d : CE B D) : CE B (plus A D) := by
  have t := (P.self (α := Nat)).leftN.test (P.const 0)
  apply ce_iff.mpr
  apply (((basic t).and ((ce_iff.mp a).comp P.self.rightN)).or
    ((basic t.neg).and ((ce_iff.mp d).comp P.self.rightN))).congr
  intro n
  by_cases h : L n = 0 <;> simp [plus,h]

theorem Reduces.combine (a : Reduces A B) (d : Reduces D B) : Reduces (plus A D) B := by
  have e : neg (plus A D) = plus (neg A) (neg D) := by
    funext n; by_cases d : L n = 0 <;> simp [neg,plus,d]
  exact ⟨a.1.combine d.1,by rw [e]; exact a.2.combine d.2⟩

end TLCA18.Oracle
