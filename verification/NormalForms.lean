import ClockCodes

/-! Classical numerical hierarchy by computable matrices. Computability
of a total map is defined by a primitive recursive witness for its graph.
This definition does not depend on the indices we are classifying. -/
namespace TLCA18.Index
open Levels

def Computable (g : Nat → Nat) :=
  ∃ r, PR r ∧ ∀ x y, g x = y ↔ ∃ s, r (pair x (pair y s)) = 1

def ManyOne (S U : Nat → Prop) :=
  ∃ g, Computable g ∧ ∀ x, S x ↔ U (g x)

def Pi₂ (S : Nat → Prop) :=
  ∃ f : Nat → Complexity.Matrix,
    Computable (fun n => code (f (L n) (L (R n)) (R (R n)))) ∧
    ∀ e, S e ↔ Complexity.Total (f e)

def Pi₃ (S : Nat → Prop) :=
  ∃ f : Nat → Input,
    Computable (fun n => code (f (L n) (L (R n)) (L (R (R n))) (R (R (R n))))) ∧
    ∀ e, S e ↔ TrueRows (f e)

def Complete₂ (S : Nat → Prop) := Pi₂ S ∧ ∀ U, Pi₂ U → ManyOne U S
def Complete₃ (S : Nat → Prop) := Pi₃ S ∧ ∀ U, Pi₃ U → ManyOne U S

theorem PR.computable {g} (a : PR g) : Computable g := by
  refine ⟨_,(a.comp PR.fst).equal PR.snd.l,?_⟩
  intro x y
  simp

theorem codeBit (b : Bool) : code b = 1 ↔ b = true := by
  cases b <;> decide

theorem codeNot (b : Bool) : code b = 0 ↔ b = false := by
  cases b <;> decide

theorem P.unary {α β : Type} [Enc α] [Full α] [Enc β] {f : α → β} (h : P f) :
    PR (fun n => code (f (read n))) := (h.comp P.self.decode).encode.num

variable {S : Nat → Prop}

/-- An existential last quantifier absorbs a positive computation witness. -/
theorem normal₂ : Pi₂ S ↔ Normal₂ S := by
  constructor
  · rintro ⟨f,⟨r,a,g⟩,e⟩
    let test := fun x i u => decide (r (pair (pair x (pair i (L u))) (pair 1 (R u))) = 1)
    have d (x i j : Nat) : f x i j = true ↔
        ∃ t, r (pair (pair x (pair i j)) (pair 1 t)) = 1 := by
      simpa only [left,right,codeBit] using g (pair x (pair i j)) 1
    refine ⟨test,?_,fun x => (e x).trans ?_⟩
    · exact ((P.ofPR a).comp ((P.self.fst.pairing
        (P.self.snd.fst.pairing P.self.snd.snd.leftN)).pairing
        ((P.const 1).pairing P.self.snd.snd.rightN))).test (P.const 1)
    · constructor
      · intro h i
        obtain ⟨j,k⟩ := h i
        obtain ⟨t,b⟩ := (d x i j).mp k
        exact ⟨pair j t,by simp [test,b]⟩
      · intro h i
        obtain ⟨u,b⟩ := h i
        exact ⟨L u,(d x i _).mpr ⟨R u,of_decide_eq_true b⟩⟩
  · rintro ⟨f,a,e⟩
    exact ⟨f,a.unary.computable,e⟩

/-- The final universal quantifier rules out a negative output at every stage.
The original matrix is total, so absence of a negative answer entails truth. -/
theorem normal₃ : Pi₃ S ↔ Normal₃ S := by
  constructor
  · rintro ⟨f,⟨r,a,g⟩,e⟩
    let test := fun x i j u =>
      !(decide (r (pair (pair x (pair i (pair j (L u)))) (pair 0 (R u))) = 1))
    have d (x i j k : Nat) : f x i j k = false ↔
        ∃ t, r (pair (pair x (pair i (pair j k))) (pair 0 t)) = 1 := by
      simpa only [left,right,codeNot] using g (pair x (pair i (pair j k))) 0
    refine ⟨test,?_,fun x => (e x).trans ?_⟩
    · exact (((P.ofPR a).comp ((P.self.fst.pairing
        (P.self.snd.fst.pairing (P.self.snd.snd.fst.pairing P.self.snd.snd.snd.leftN))).pairing
        ((P.const 0).pairing P.self.snd.snd.snd.rightN))).test (P.const 1)).neg
    · constructor
      · intro h i
        obtain ⟨j,k⟩ := h i
        refine ⟨j,fun u => ?_⟩
        have no : r (pair (pair x (pair i (pair j (L u)))) (pair 0 (R u))) ≠ 1 :=
          fun b => Bool.false_ne_true (((d x i j (L u)).mpr ⟨R u,b⟩).symm.trans (k _))
        simp [test,no]
      · intro h i
        obtain ⟨j,b⟩ := h i
        refine ⟨j,fun k => ?_⟩
        cases u : f x i j k with
        | true => rfl
        | false =>
          obtain ⟨t,z⟩ := (d _ _ _ _).mp u
          have m := b (pair k t)
          simp [test,z] at m
  · rintro ⟨f,a,e⟩
    exact ⟨f,(P.unary a).computable,e⟩

end TLCA18.Index
