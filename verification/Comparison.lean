import BerSound
import EnumerableActivity
import SpectrumResult
import OracleLabels

/-! Explicit corollaries for equality of Peng's response trees. -/
namespace TLCA18.Ber
open Interaction T Index

def treeEq (m : Mode) (p q : T) := response m p = response m q

theorem responseEq (m : Mode) : treeEq m = NamedEquiv m.obs :=
  funext fun p => funext fun q => propext (Interaction.main m p q).symm

theorem treeTop :
    Kleene.Complete₃ (AtFixed (treeEq .top)) ∧ Kleene.Complete₃ (AtPair (treeEq .top)) := by
  rw [responseEq]
  exact topComplete

theorem treeEmpty :
    Kleene.Complete₃ (AtFixed (treeEq (.active (fun _ => False)))) ∧
    Kleene.Complete₃ (AtPair (treeEq (.active (fun _ => False)))) := by
  rw [responseEq]
  exact emptyComplete

def exact₄ (m : Mode) :=
  Complete₄ (AtFixed (treeEq m)) ∧ Complete₄ (AtPair (treeEq m))

theorem treeStrong : exact₄ .strong := by
  unfold exact₄
  rw [responseEq]
  exact strongComplete

theorem treeHead : exact₄ .head := by
  unfold exact₄
  rw [responseEq]
  exact headComplete

theorem treeNormal {X} (d : Enumerable X) (i : X ident) (t : ∀ p, X p → Normal p) :
    exact₄ (.active X) := by
  unfold exact₄
  rw [responseEq]
  exact normalComplete d i t

theorem treeIdentity : exact₄ (.active (fun p => p = ident)) := by
  unfold exact₄
  rw [responseEq]
  exact identityComplete

theorem treeSpectrum :
    ∃ x : T → Bool, P x ∧
      Kleene.Complete₂ (fun n => treeEq (.active (fun t => x t = true))
        (Spectrum.key 0) (read n)) ∧
      Kleene.Complete₂ (AtPair (treeEq (.active (fun t => x t = true)))) := by
  obtain ⟨x,a,b⟩ := Spectrum.complete
  refine ⟨x,a,?_⟩
  rw [responseEq]
  exact b

theorem labelControls (i a : Nat) :
    Seen (.var i) [] (i+2) ∧ Seen ident [] 0 ∧ Seen (loop ⬝ ident) [] 1 ∧
    Seen (loop ⬝ ident) [1,0] 2 ∧ ¬ Seen (loop ⬝ ident) [2] a ∧
    ¬ Seen (loop ⬝ ident) [0] a := by
  refine ⟨.var .refl,.lam .refl,.app .refl loop_root.noLam,
    .right .refl loop_root.noLam (.body .refl (.var .refl)),?_,?_⟩
  · simp [appLabel loop_root.noLam]
  · simp [appLabel loop_root.noLam,bottom.mp loop_root]

theorem bothOutcomes : ∃ p q : T, p.Closed ∧ q.Closed ∧
    treeEq .strong p reference ∧ ¬ treeEq .strong q reference ∧
    treeEq .head p reference ∧ ¬ treeEq .head q reference ∧
    treeEq (.active (fun t => t = ident)) p reference ∧
    ¬ treeEq (.active (fun t => t = ident)) q reference := by
  have h : Pi₄ (fun n => n = 0) := normal₄.mpr
    ⟨fun n _ _ _ _ => decide (n = 0), P.self.fst.test (P.const 0),by simp [accepts]⟩
  obtain ⟨g,_,r⟩ := simultaneous₄ h
  have a := r 0
  have b := r 1
  have d (t : T) (e : t = ident) : Normal t := e ▸ Normal.lam (.var 0)
  simp only [responseEq]
  exact ⟨read (g 0),read (g 1),a.1,b.1,a.2.1.mp rfl,fun e => Nat.one_ne_zero (b.2.1.mpr e),
    a.2.2.1.mp rfl,fun e => Nat.one_ne_zero (b.2.2.1.mpr e),
    (a.2.2.2 (fun t => t = ident) rfl d).mp rfl,fun e => Nat.one_ne_zero ((b.2.2.2 (fun t => t = ident) rfl d).mpr e)⟩

end TLCA18.Ber
