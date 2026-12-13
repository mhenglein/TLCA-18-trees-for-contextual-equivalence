import DegreeStrict

/-! One fixed primitive recursive parameter. The same closed source
term codes a predicate and its complement against different constants. -/
namespace TLCA18.Degree
open Interaction T Index Ber Realizer Coding

def machine (f s : T) (e : Nat) := gen (f ⬝ church e) s ⬝ tick s 0

theorem machineP (f s) : P (machine f s) := by
  have h := (P.const f).app churchP
  have a : P (fun e => engine (f ⬝ church e) s) := by
    unfold engine
    exact (((((h.app (P.const _)).app (P.const _)).app (P.const _)).app
      (P.const _)).lam.lam.lam)
  have k : P (fun e => gen (f ⬝ church e) s) :=
    ((((a.app a).app (P.const _)).app (P.const _)).app (P.const _)).lam
  exact k.app (P.const _)

theorem machines {S} (h : Pi₂ S) :
    ∃ u : Nat → T, P u ∧ ∀ n, (u n).Closed ∧ ¬ CanLam (u n) ∧ (S n ↔ Root (u n)) := by
  obtain ⟨F,z,w⟩ := normal₂.mp h
  let G := fun (n _ j k : Nat) => !(F n j k)
  have r : MatrixPR G := (z.comp (P.self.fst.mk P.self.snd.snd)).neg
  obtain ⟨f,a,d⟩ := realTest (f := signals G) (eventP r)
  obtain ⟨s,b,c⟩ := Real.succ
  refine ⟨machine f s,machineP _ _,fun n => ?_⟩
  refine ⟨(genClosed (a.app (churchClosed n)) b).app (ticks b c 0).1,?_⟩
  have t := atRow a d b c n 0
  have eq : S n ↔ ¬ ∃ j, ∀ k, G n 0 j k = true := by
    rw [w]
    simp [G,Complexity.Total]
  by_cases y : S n
  · have v := t.2 (eq.mp y)
    exact ⟨v.noLam,⟨fun _ => v,fun _ => y⟩⟩
  · obtain ⟨u,g,j⟩ := t.1 (Classical.byContradiction (fun x => y (eq.mpr x)))
    exact ⟨fun e => app_not_lam g.noLam (CanLam.forward j.red e),
      ⟨fun e => (y e).elim,fun e => (root_iff.mp e ⟨_,j.red,g.noLam⟩).elim⟩⟩

def family (u : Nat → T) (n : Nat) :=
  if decide (n = 0) then loop else if decide (n = 1) then fixedRow else u (n-2)

theorem build {S} (h : Pi₂ S) :
    ∃ m : Bank, m.term 0 = loop ∧ m.term 1 = fixedRow ∧
      ∀ n, S n ↔ Root (m.term (n+2)) := by
  obtain ⟨u,a,d⟩ := machines h
  have p : P (family u) :=
    (P.self.test (P.const 0)).select (P.const _) ((P.self.test (P.const 1)).select
      (P.const _) (a.comp (P.self.minus (P.const 2))))
  have ok (n) : (family u n).Closed ∧ ¬ CanLam (family u n) := by
    unfold family
    split
    · exact ⟨loop_closed,loop_root.noLam⟩
    split
    · exact ⟨fixedClosed,app_not_lam loop_root.noLam⟩
    exact ⟨(d _).1,(d _).2.1⟩
  refine ⟨⟨family u,p,fun n => (ok n).1,fun n => (ok n).2⟩,rfl,rfl,fun n => ?_⟩
  change S n ↔ Root (family u (n+2))
  simpa [family] using (d n).2.2

def Problem (x : T → Bool) := AtPair (Spectrum.relation x)

theorem controls {S} (h : Pi₂ S) :
    ∃ m : Bank, ∃ v : Nat → T, P v ∧ ∀ n, (v n).Closed ∧
      (S n ↔ Agree m (v n) loop) ∧ (¬ S n ↔ Agree m (v n) fixedRow) := by
  obtain ⟨m,a,b,r⟩ := build h
  refine ⟨m,fun n => m.term (n+2),m.eff.comp (P.self.plus (P.const _)),fun n =>
    ⟨m.closed _,?_⟩⟩
  have yes := bankEq m (n+2) 0
  have no := bankEq m (n+2) 1
  have z : ¬ Root fixedRow := fun g => root_iff.mp g ⟨_,.refl,loop_root.noLam⟩
  rw [a] at yes
  rw [b] at no
  simp only [yes,no,loop_root,z,iff_true,iff_false,r,and_self]

theorem compare {S m} {v : Nat → T} {t : T} (a : P v)
    (h : ∀ n, S n ↔ Agree m (v n) t) : ManyOne S (decision m) := by
  refine ⟨_,(a.encode.num.mk (PR.const (code t))).computable,fun n => ?_⟩
  simpa [decision,AtPair] using h n

/-- The same X works between any chosen complete representatives.
The second bound applies to the complement of the full problem too. -/
theorem intermediate :
    ∃ x : T → Bool, P x ∧ Pi₃ (Problem x) ∧ Pi₃ (negation (Problem x)) ∧
      ∀ S V, Complete₂ S → Complete₃ V →
        Strict S (Problem x) ∧ Strict (Problem x) V := by
  obtain ⟨m,v,a,h⟩ := controls return_complete.1
  refine ⟨flag m,flagP _,(both m).1,(both m).2,fun S V c d => ?_⟩
  obtain ⟨k,b,g⟩ := return_complete.2 S c.1
  have yes : ManyOne S ReturnsAt := ⟨k,b,g⟩
  have no : ManyOne (negation S) (negation ReturnsAt) := ⟨k,b,fun n => not_congr (g n)⟩
  exact gap c d (compose yes (compare a (fun n => (h n).2.1)))
    (compose no (compare a (fun n => (h n).2.2))) (both m).1 (both m).2

/-- Both endpoints can themselves be relative-activity comparisons. -/
theorem threeParameters :
    ∃ x y : T → Bool, P x ∧ P y ∧ Complete₂ (Problem x) ∧
      Strict (Problem x) (Problem y) ∧ Strict (Problem y) (Problem (fun _ => false)) ∧
      Complete₃ (Problem (fun _ => false)) := by
  obtain ⟨x,f,_,l⟩ := Spectrum.complete
  rw [Kleene.eq₂] at l
  have r := emptyComplete.2
  rw [Kleene.eq₃] at r
  have z : Problem (fun _ => false) = AtPair (NamedEquiv (SA (fun _ => False))) := by
    simp [Problem,Spectrum.relation]
  rw [z]
  obtain ⟨y,g,_,_,w⟩ := intermediate
  obtain ⟨a,b⟩ := w _ _ l r
  exact ⟨x,y,f,g,l,a,b,r⟩

end TLCA18.Degree
