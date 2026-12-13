import RibbonData

/-! Fit clean active rows to the tag order used by the two tapes. -/
namespace TLCA18.Ribbon
open Interaction T Index Ber Degree Oracle
open Series (pairedMatrix pairedMatrixP term termP)

def address (z : Nat) := pair (L (L z)) (pair (R (L z)) (R z))

def physical (n : Nat) := pair (pair (L n) (L (R n))) (R (R n))

theorem inverse (n : Nat) : address (physical n) = n := by
  simp [address,physical]

theorem addressP : P address :=
  P.self.leftN.leftN.pairing (P.self.leftN.rightN.pairing P.self.rightN)

theorem physicalP : P physical :=
  (P.self.leftN.pairing P.self.rightN.leftN).pairing P.self.rightN.rightN

def tape (f g s : T) (b e k : Nat) :=
  Ribbon.stream (Ber.build f g s (pair b e)) s (tag e) k

theorem tapeP (f g s : T) :
    P (fun z : Nat × Nat × Nat => tape f g s z.1 z.2.1 z.2.2) := by
  unfold tape Ribbon.stream tag
  have a : P (fun z : T × T => Ribbon.emit z.1 s z.2) := by
    unfold Ribbon.emit
    numeric []
  have b : P (fun z : Nat × Nat × Nat => Ber.build f g s (pair z.1 z.2.1)) :=
    (Degree.buildP f g s).comp (P.self.fst.pairing P.self.snd.fst)
  have d := a.comp (b.mk (P.self.snd.fst.plus (P.const 1)).numeral)
  exact ((d.app d).app ((Series.tickP s).comp P.self.snd.snd)).app
    (P.self.snd.snd.plus (P.const 1)).numeral

theorem supply {P₀ : Pred} (h : CE second P₀) :
    ∃ s : Store, ∀ X : T → Prop, X ident → ∀ i, SA X (s.body i) ↔ P₀ i := by
  let answers : Pred := fun z => P₀ (address z)
  have cost : CE second answers := ce_iff.mpr ((ce_iff.mp h).comp addressP)
  have hPi : Pi₃ (fun n => ¬ answers n) := sigmaThree cost
  obtain ⟨f,hf,source⟩ := normal₃.mp hPi
  let G : Ber.Matrix₄ := pairedMatrix f
  have hG : Ber.TablePR G := pairedMatrixP hf
  obtain ⟨u,uc,downH⟩ := Ber.realTriple
    (f := fun e i => Ber.down (Ber.depth (G e i))) (Ber.downP hG)
  obtain ⟨v,vc,riseH⟩ := Ber.realTriple
    (f := fun e i => Ber.rise (Ber.depth (G e i))) (Ber.riseP hG)
  obtain ⟨w,wc,stepH⟩ := Realizer.Real.succ
  have goodEq (z : Nat) :
      Ber.good (G (L z) (R z)) ↔ answers z := by
    have h : Ber.good (markMatrix f z 0) ↔ ¬ Levels.TrueRows (f z) :=
      markGood (F := f) (n := z)
    have eq := source z
    rw [show G (L z) (R z) = markMatrix f z 0 by
      simp [G,pairedMatrix]]
    rw [h]
    constructor
    · intro q
      apply Classical.byContradiction
      intro n
      exact q (eq.mp n)
    · intro q
      intro n
      exact (eq.mpr n) q
  have darkTerm (z : Nat) : ¬ CanLam (term u v w z) := by
    have h := Ber.activeRow (F := G) uc vc wc stepH downH riseH (L z) (R z)
    simpa [term] using h.2.1
  have closedTerm (z : Nat) : (term u v w z).Closed := by
    have h := Ber.startClosed (uc.app (Coding.churchClosed (L z)))
      (vc.app (Coding.churchClosed (L z))) wc
    exact h.app (Realizer.ticks wc stepH (R z)).1
  have obsTerm (X : T → Prop) (x : X ident) (z : Nat) :
      SA X (term u v w z) ↔ answers z := by
    have h := Ber.activeRow (F := G) uc vc wc stepH downH riseH (L z) (R z)
    have obs : SA X (term u v w z) ↔ Ber.good (G (L z) (R z)) := by
      simpa [term] using h.2.2 X x
    exact obs.trans (goodEq z)
  have cleanTerm (z : Nat) : Tagged.Clean (term u v w z) :=
    Tagged.cleanRow (F := G) uc vc wc stepH downH riseH (L z) (R z)
  let body := fun n => term u v w (physical n)
  have runTape (b e : Nat) :
      Tape (tape u v w b e) (fun k => decorate (pair e k) (body (pair b (pair e k)))) := by
    have cl : (Ber.build u v w (pair b e)).Closed := by
      exact Ber.startClosed (uc.app (Coding.churchClosed _))
        (vc.app (Coding.churchClosed _)) wc
    have tc := Labels.numeralClosed (e+1)
    refine ⟨Ribbon.streamClosed cl wc tc stepH, fun _ => ⟨_,_,rfl⟩,fun k => ?_⟩
    simpa only [body,physical,term,left,right,decorate,tag,tape] using
      Ribbon.streamStep cl wc tc stepH k
  refine ⟨⟨body,(termP u v w).comp physicalP,fun i => closedTerm (physical i),
    fun i => darkTerm (physical i),fun i => cleanTerm (physical i),
    tape u v w,tapeP u v w,runTape⟩,fun X x i => ?_⟩
  change SA X (term u v w (physical i)) ↔ P₀ i
  simpa only [answers,inverse] using obsTerm X x (physical i)

end TLCA18.Ribbon
