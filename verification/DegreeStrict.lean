import DegreeUpper

/-! Strictness without assuming a hierarchy theorem. The diagonal
quantifies over all outputs of running a program on its own index. -/
namespace TLCA18.Degree
open Index

abbrev SetN := Nat → Prop
def negation (S : SetN) (x : Nat) := ¬ S x
def diag (S : SetN) (e : Nat) := ∀ y, Run e e y → S y
def Strict (S U : SetN) := ManyOne S U ∧ ¬ ManyOne U S

variable {S U V : SetN}

theorem compose (h : ManyOne S U) (k : ManyOne U V) : ManyOne S V := by
  obtain ⟨a,x,r⟩ := h
  obtain ⟨b,y,t⟩ := k
  refine ⟨fun n => b (a n),?_,fun n => (r n).trans (t _)⟩
  apply (Kleene.total_iff _).mp
  have d := Kleene.Partial.comp ((Kleene.total_iff _).mpr y) ((Kleene.total_iff _).mpr x)
  have eq : (fun x t => ∃ z, Kleene.value a x z ∧ Kleene.value b z t) =
      Kleene.value (fun n => b (a n)) := by
    funext i j
    simp [Kleene.value]
  exact eq ▸ d

theorem diagonal (S) : ¬ ManyOne (diag S) (negation S) := by
  rintro ⟨g,b,d⟩
  obtain ⟨e,r⟩ := computes_iff g |>.mp b
  have eq : diag S e ↔ S (g e) :=
    ⟨fun h => h _ (r e),fun h y a => deterministic (r e) a ▸ h⟩
  have z : S (g e) ↔ ¬ S (g e) := eq.symm.trans (d e)
  exact (fun k => z.mp (z.mpr k) (z.mpr k)) (fun a => z.mp a a)

def skips (x i : Nat) := !(decide (sim x x (L (R i)) = L i + 1))

theorem skipsP {α : Type} [Enc α] {x i : α → Nat} (h : P x) (k : P i) :
    P (fun z => skips (x z) (i z)) :=
  ((programs.simulate h h k.rightN.leftN).test (k.leftN.plus (P.const 1))).neg

theorem skip_iff {x i} : skips x i = false ↔ sim x x (L (R i)) = L i + 1 := by
  simp [skips]

theorem diag₂ (h : Pi₂ S) : Pi₂ (diag S) := by
  obtain ⟨f,a,d⟩ := normal₂.mp h
  have p : rowPR f := a
  refine normal₂.mpr ⟨fun x i j => skips x i || f (L i) (R (R i)) j,?_,fun x => ?_⟩
  · numeric [skipsP,p.readAt]
  constructor
  · intro v i
    cases e : skips x i with
    | true => exact ⟨0,by simp [e]⟩
    | false =>
      have k := v (L i) (exactRun.mp ⟨_,skip_iff.mp e⟩)
      obtain ⟨j,w⟩ := (d _).mp k (R (R i))
      exact ⟨j,by simp [w]⟩
  · intro u y r
    obtain ⟨t,b⟩ := exactRun.mpr r
    apply (d _).mpr
    intro i
    obtain ⟨j,w⟩ := u (pair y (pair t i))
    exact ⟨j,by simpa [skips,b] using w⟩

theorem diag₃ (h : Pi₃ S) : Pi₃ (diag S) := by
  obtain ⟨f,a,d⟩ := normal₃.mp h
  refine normal₃.mpr ⟨fun x i j k => skips x i || f (L i) (R (R i)) j k,?_,fun x => ?_⟩
  · unfold MatrixPR
    numeric [skipsP,a.applyAt]
  constructor
  · intro v i
    cases e : skips x i with
    | true => exact ⟨0,fun _ => by simp [e]⟩
    | false =>
      have k := v (L i) (exactRun.mp ⟨_,skip_iff.mp e⟩)
      obtain ⟨j,w⟩ := (d _).mp k (R (R i))
      exact ⟨j,fun k => by simp [w]⟩
  · intro u y r
    obtain ⟨t,b⟩ := exactRun.mpr r
    apply (d _).mpr
    intro i
    obtain ⟨j,w⟩ := u (pair y (pair t i))
    exact ⟨j,fun k => by simpa [skips,b] using w k⟩

theorem gap (x : Complete₂ S) (z : Complete₃ V)
    (l : ManyOne S U) (r : ManyOne (negation S) U)
    (a : Pi₃ U) (b : Pi₃ (negation U)) : Strict S U ∧ Strict U V := by
  refine ⟨⟨l,fun f => ?_⟩,⟨z.2 U a,fun g => ?_⟩⟩
  · obtain ⟨k,c,e⟩ := compose r f
    have flip : ManyOne S (negation S) :=
      ⟨k,c,fun n => by simpa only [negation,Classical.not_not] using not_congr (e n)⟩
    exact diagonal S (compose (x.2 _ (diag₂ x.1)) flip)
  · obtain ⟨k,c,e⟩ := compose (z.2 _ (diag₃ b)) g
    exact diagonal (negation U) ⟨k,c,fun n => by simpa [negation] using e n⟩

end TLCA18.Degree
