import SpectrumParameter

/-! A full Π₂ example with one decidable parameter, and a uniform
restriction theorem for arbitrary Π₂ sets. -/
namespace TLCA18.Spectrum
open Interaction T Index Complexity Ber

def relation (x : T → Bool) := NamedEquiv (SA (fun t => x t = true))
def against (x : T → Bool) (n : Nat) := relation x (key 0) (read n)

theorem uniform {f : Grid} (h : rowPR f) {a b : Nat → T} (x : P a) (y : P b) :
    Pi₂ (fun n => relation (flag f) (a n) (b n)) := by
  have eq (e) : relation (flag f) (a e) (b e) ↔
      Total (fun n => atStage f n (a e) (b e)) := by
    rw [show relation (flag f) = NamedEquiv (SA (parameter f)) from rfl,characterize]
    simp only [Limit,rel_iff,Total]
  exact normal₂.mpr ⟨_,(stageP h).comp
    (P.self.snd.fst.mk ((x.comp P.self.fst).mk ((y.comp P.self.fst).mk P.self.snd.snd))),eq⟩

theorem keyP : P (fun i => key (i+1)) :=
  (P.const loop).app (P.self.plus (P.const 1)).numeral

theorem closedKey (n) : (key n).Closed := loop_closed.app (Labels.numeralClosed n)

theorem represent {S} (h : Pi₂ S) :
    ∃ x : T → Bool, P x ∧
      (∀ {a b : Nat → T}, P a → P b → Pi₂ (fun n => relation x (a n) (b n))) ∧
      ∀ n, S n ↔ relation x (key 0) (key (n+1)) := by
  obtain ⟨f,a,e⟩ := normal₂.mp h
  exact ⟨flag f,flagP a,fun u v => uniform a u v,fun n =>
    (e n).trans ((restriction f n).symm.trans (characterize f _ _).symm)⟩

theorem mapAfter {a b} (x : Computable a) (y : PR b) :
    Computable (fun n => b (a n)) := by
  apply (Kleene.total_iff _).mp
  have d := Kleene.Partial.comp (.basic y) ((Kleene.total_iff _).mpr x)
  have eq : (fun x t => ∃ z, Kleene.value a x z ∧ Kleene.value b z t) =
      Kleene.value (fun n => b (a n)) := by
    funext i j
    simp [Kleene.value]
  exact eq ▸ d

theorem complete :
    ∃ x : T → Bool, P x ∧ Kleene.Complete₂ (against x) ∧
      Kleene.Complete₂ (AtPair (relation x)) := by
  obtain ⟨x,a,b,c⟩ := represent return_complete.1
  rw [Kleene.eq₂]
  refine ⟨x,a,⟨b (P.const _) P.self.decode,?_⟩,
    ⟨b P.self.leftN.decode P.self.rightN.decode,?_⟩⟩
  · intro U h
    obtain ⟨g,d,k⟩ := return_complete.2 U h
    refine ⟨_,mapAfter d keyP.encode.num,fun n => (k n).trans ((c (g n)).trans ?_)⟩
    simp [against]
  · intro U h
    obtain ⟨g,d,k⟩ := return_complete.2 U h
    refine ⟨_,mapAfter d ((PR.const (code (key 0))).mk keyP.encode.num),
      fun n => (k n).trans ((c (g n)).trans ?_)⟩
    simp [AtPair]

end TLCA18.Spectrum
