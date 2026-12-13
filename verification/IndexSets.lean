import NormalForms

/-! The numerical results use just three properties of a programming
system. The concrete instance is supplied separately. -/
namespace TLCA18.Index
open Interaction T Classification Levels

def Answers (s : Nat → Nat → Nat → Nat) (e x y : Nat) := ∃ t, s e x t = y+1

/-- At a given stage, zero denotes no answer. Output y is recorded as y+1. -/
structure Numbering where
  sim : Nat → Nat → Nat → Nat
  bounded : P (fun z : Three => sim z.1 z.2.1 z.2.2)
  unique : ∀ {e x y z}, Answers sim e x y → Answers sim e x z → y = z
  insert : ∀ {f}, PR f → ∃ g, PR g ∧ ∀ n x, Answers sim (g n) x (f (pair n x))

namespace Numbering
variable (D : Numbering)

def Accept (e : Nat) (p : T) := Answers D.sim e (code p) 1
def Decider (e : Nat) := ∀ x, Answers D.sim e x 0 ∨ Answers D.sim e x 1
def Primitive (e : Nat) := ∃ f, PR f ∧ ∀ x, Answers D.sim e x (f x)
def RecoversAt (e : Nat) := Recovers (D.Accept e)
def Recovery (e : Nat) := D.Decider e ∧ D.RecoversAt e
def Return (e : Nat) := D.Decider e ∧ Returns (D.Accept e)
def Good (e : Nat) := D.Decider e ∧ D.Primitive e ∧ Returns (D.Accept e)

variable {α : Type} [Enc α]
theorem simulate {e x s : α → Nat} (h : P e) (k : P x) (l : P s) :
    P (fun i => D.sim (e i) (x i) (s i)) :=
  D.bounded.comp (h.mk (k.mk l))

theorem program_graph {f : Nat → Nat} {e : Nat} (h : ∀ x, Answers D.sim e x (f x)) :
    Computable f := by
  have r : P (fun n : Nat => decide (D.sim e (L n) (R (R n)) = L (R n) + 1)) :=
    (D.simulate (P.const e) P.self.leftN P.self.rightN.rightN).test
      (P.self.rightN.leftN.plus (P.const 1))
  refine ⟨_,r.unary,fun x y => ?_⟩
  change f x = y ↔ ∃ s, code (decide
    (D.sim e (L (pair x (pair y s))) (R (R (pair x (pair y s)))) =
      L (R (pair x (pair y s)))+1)) = 1
  simp only [left,right,codeBit,decide_eq_true_eq]
  exact ⟨fun a => a ▸ h x,fun b => D.unique (h x) b⟩

def positive (e : Nat) (t : T) (s : Nat) := decide (D.sim e (code t) s = 2)

theorem positive_staged : Staged D.positive :=
  (D.simulate P.self.fst P.self.snd.fst.encode P.self.snd.snd).test (P.const 2)

theorem lang (e : Nat) : Lang D.positive e = D.Accept e := by
  funext t
  simp [Lang,positive,Accept,Answers]

theorem decider_bound : Normal₂ D.Decider := by
  refine ⟨fun e x k => decide (D.sim e x k = 1) || decide (D.sim e x k = 2),?_,?_⟩
  · exact (D.bounded.test (P.const 1)).disj (D.bounded.test (P.const 2))
  · intro e
    simp only [Decider,Answers,Complexity.Total,Bool.or_eq_true,decide_eq_true_eq,exists_or]

theorem return_bound : Pi₂ D.Return := by
  apply normal₂.mpr
  have r := returnsBound D.positive_staged
  simp only [D.lang] at r
  exact D.decider_bound.and r

/-- Uniform compilation of any primitive recursive family on open terms.
The same numerical map handles every parameter value. -/
theorem compile {b : Nat → T → Bool} (h : P (fun p : Nat × T => b p.1 p.2)) :
    ∃ g, PR g ∧ ∀ n, D.Decider (g n) ∧ D.Primitive (g n) ∧
      D.Accept (g n) = (fun t => b n t = true) := by
  let f := fun u => code (b (L u) (read (R u)))
  have a : PR f := h.unary
  obtain ⟨g,j,k⟩ := D.insert a
  have w (i x : Nat) : Answers D.sim (g i) x (code (b i (read x))) := by
    simpa only [f,left,right] using k i x
  refine ⟨g,j,fun i => ⟨?_,?_,?_⟩⟩
  · intro x
    have v := w i x
    cases e : b i (read x) with
    | false => rw [e] at v; exact .inl v
    | true => rw [e] at v; exact .inr v
  · exact ⟨_,a.comp ((PR.const i).mk PR.id),k i⟩
  · funext t
    have v := w i (code t)
    rw [recover] at v
    apply propext
    exact ⟨fun d => (codeBit _).mp (D.unique v d),fun d => by rw [d] at v; exact v⟩

/-- The output promise is independent of the truth value of the source. -/
theorem hard₃ {S : Nat → Prop} (h : Pi₃ S) :
    ∃ g, PR g ∧ ∀ n, D.Good (g n) ∧ (S n ↔ D.RecoversAt (g n)) := by
  obtain ⟨F,hf,k⟩ := normal₃.mp h
  obtain ⟨t,r⟩ := Realizer.searchTerm
  obtain ⟨g,a,u⟩ := D.compile (b := fun i => Diagonal.membership Coding.quoteData t (F i))
    (membershipP t hf)
  refine ⟨g,a,fun n => ?_⟩
  obtain ⟨c,b,x⟩ := u n
  have q := Coding.reductionFor r (F n)
  unfold Good RecoversAt
  rw [x]
  exact ⟨⟨c,b,q.1⟩,(k n).trans q.2.symm⟩

theorem hard₂ {S : Nat → Prop} (h : Pi₂ S) :
    ∃ g, PR g ∧ ∀ n, D.Decider (g n) ∧ D.Primitive (g n) ∧ Separates (D.Accept (g n)) ∧
      (S n ↔ Returns (D.Accept (g n))) := by
  obtain ⟨F,hf,k⟩ := normal₂.mp h
  obtain ⟨g,a,u⟩ := D.compile (b := fun i => Complexity.test (F i)) (clockTestP hf)
  refine ⟨g,a,fun n => ?_⟩
  obtain ⟨c,b,x⟩ := u n
  rw [x]
  exact ⟨c,b,Complexity.separates _,(k n).trans Complexity.returning.symm⟩

theorem return_complete : Complete₂ D.Return := by
  refine ⟨D.return_bound,fun _ h => ?_⟩
  obtain ⟨g,a,u⟩ := D.hard₂ h
  exact ⟨g,a.computable,fun n => ((u n).2.2.2).trans
    ⟨fun k => ⟨(u n).1,k⟩,And.right⟩⟩

end Numbering
end TLCA18.Index
