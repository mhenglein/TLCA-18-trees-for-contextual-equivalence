import UniqueTower
import MarkBank
import TopSync

/-! A single bank carries the paired first-survivor bits.

The numerical source is a predicate `D` enumerable in the second jump.  The
bank index is split as a row and a tape position.  The row controls the two
copies (`0` and `1`) and the tape position is the candidate in that row.
The active-row construction is used directly, rather than through the
one-based helper in `MarkBank`, so every bank entry is top-normal.
-/
namespace TLCA18.Series
open Interaction T Index Oracle Ber Degree

def candidate (z : Nat) := pair (R (L z)) (R z)

def bits (D : Pred) (z : Nat) :=
  UniqueRows.earlier D (candidate z) ∧ (L (L z) = 0 ∨ D (candidate z))

structure Supply (D : Pred) where
  m : Degree.Bank
  tape : Nat → Nat → Nat → T
  eff : P (fun z : Nat × Nat × Nat => tape z.1 z.2.1 z.2.2)
  bits : Pred
  top : ∀ z, Top (m.term z)
  obs : ∀ X : T → Prop, X ident → ∀ z, SA X (m.term z) ↔ bits z
  run : ∀ b e, Ber.Tape (tape b e) (fun t => m.term (pair (pair b e) t))
  same : ∀ e t, (bits (pair (pair 0 e) t) ↔ bits (pair (pair 1 e) t)) ↔
    ¬ UniqueRows.winner D (pair e t)

theorem candidateP : P candidate := by
  exact (P.self.leftN.rightN).pairing P.self.rightN

theorem sideP : P (fun z : Nat => L (L z)) := by
  exact P.self.leftN.leftN

theorem bitsCE {D : Pred} (a : CE second D) : CE second (bits D) := by
  have early : Semi second (fun z => UniqueRows.earlier D (candidate z)) :=
    (ce_iff.mp (UniqueRows.earlierCE (B := second) a)).comp candidateP
  have datum : Semi second (fun z => D (candidate z)) :=
    (ce_iff.mp a).comp candidateP
  have zero : Semi second (fun z => L (L z) = 0) :=
    (basic (B := second) (sideP.test (P.const 0))).congr (fun z => by simp)
  apply ce_iff.mpr
  exact (early.and (zero.or datum)).congr (fun z => by rfl)

theorem bitsReduces {D F : Pred} (_a : CE second D) (d : Reduces D F) :
    Reduces (bits D) F := by
  have earlyD : Reduces (UniqueRows.earlier D) F :=
    UniqueRows.earlierLe d
  have earlyF : Semi F (fun z => UniqueRows.earlier D (candidate z)) :=
    (ce_iff.mp earlyD.1).comp candidateP
  have datumF : Semi F (fun z => D (candidate z)) :=
    (ce_iff.mp d.1).comp candidateP
  have noEarlyF : Semi F (fun z => ¬ UniqueRows.earlier D (candidate z)) :=
    (ce_iff.mp earlyD.2).comp candidateP
  have noDatumF : Semi F (fun z => ¬ D (candidate z)) :=
    (ce_iff.mp d.2).comp candidateP
  have zeroF : Semi F (fun z => L (L z) = 0) :=
    (basic (B := F) (sideP.test (P.const 0))).congr (fun z => by simp)
  have nonzeroF : Semi F (fun z => ¬ L (L z) = 0) :=
    (basic (B := F) (sideP.test (P.const 0)).neg).congr (fun z => by simp)
  have yes : CE F (bits D) := by
    apply ce_iff.mpr
    exact (earlyF.and (zeroF.or datumF)).congr (fun z => by rfl)
  have no : CE F (fun z => ¬ bits D z) := by
    apply ce_iff.mpr
    exact (noEarlyF.or (nonzeroF.and noDatumF)).congr (fun z => by
      by_cases h : UniqueRows.earlier D (candidate z) <;> simp [bits,h])
  exact ⟨yes,no⟩

theorem tickP (s : T) : P (Realizer.tick s) := by
  have h : P (fun p : Nat × Nat => Realizer.tick s p.2) := by
    apply P.iter (u := fun _ : Nat => Realizer.tick s)
      (s := fun _ _ p => s ⬝ p) (P.const (Coding.church 0)) _
      (fun _ _ => by rfl)
    numeric []
  exact h.comp (P.self.mk P.self)

def pairedMatrix (f : Nat → Levels.Input) : Ber.Matrix₄ :=
  fun e i => markMatrix f (pair e i) 0

theorem pairedMatrixP {f : Nat → Levels.Input} (h : MatrixPR f) :
    Ber.TablePR (pairedMatrix f) := by
  unfold Ber.TablePR pairedMatrix
  exact (h.applyAt (P.self.fst.pairing P.self.snd.fst)
    P.self.snd.snd.fst P.self.snd.snd.snd.fst P.self.snd.snd.snd.snd).neg

def term (f g s : T) (n : Nat) :=
  Ber.build f g s (L n) ⬝ Realizer.tick s (R n)

theorem termP (f g s : T) : P (term f g s) := by
  exact (Degree.buildP f g s).comp P.self.leftN |>.app
    ((tickP s).comp P.self.rightN)

def tape (f g s : T) (b e t : Nat) :=
  Ber.stream (Ber.build f g s (pair b e)) s t

theorem emitP (s : T) : P (fun g : T => Ber.emit g s) := by
  unfold Ber.emit
  numeric []

theorem streamP (s : T) :
    P (fun z : T × Nat => Ber.stream z.1 s z.2) := by
  unfold Ber.stream
  have e : P (fun z : T × Nat => Ber.emit z.1 s) :=
    (emitP s).comp P.self.fst
  have k : P (fun z : T × Nat => Realizer.tick s z.2) :=
    (tickP s).comp P.self.snd
  exact (e.app e).app k

set_option maxHeartbeats 700000 in
theorem tapeP (f g s : T) :
    P (fun z : Nat × Nat × Nat => tape f g s z.1 z.2.1 z.2.2) := by
  have h : P (fun z : Nat × Nat × Nat =>
      (Ber.build f g s (pair z.1 z.2.1),z.2.2)) :=
    ((Degree.buildP f g s).comp (P.self.fst.pairing P.self.snd.fst)).pairing
      P.self.snd.snd
  have q := (streamP s).comp h
  simpa only [tape] using q

theorem supply {D F : Pred} (a : CE second D) (d : Reduces D F) :
    ∃ s : Supply D, Reduces s.bits F := by
  have hPi : Pi₃ (fun n => ¬ bits D n) := sigmaThree (bitsCE a)
  obtain ⟨f,hf,source⟩ := normal₃.mp hPi
  let G : Ber.Matrix₄ := pairedMatrix f
  have hG : Ber.TablePR G := pairedMatrixP hf
  obtain ⟨u,uc,downH⟩ := Ber.realTriple
    (f := fun e i => Ber.down (Ber.depth (G e i))) (Ber.downP hG)
  obtain ⟨v,vc,riseH⟩ := Ber.realTriple
    (f := fun e i => Ber.rise (Ber.depth (G e i))) (Ber.riseP hG)
  obtain ⟨w,wc,stepH⟩ := Realizer.Real.succ
  have goodEq (z : Nat) :
      Ber.good (G (L z) (R z)) ↔ bits D z := by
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
  have topTerm (z : Nat) : Top (term u v w z) := by
    have h := Ber.activeRow (F := G) uc vc wc stepH downH riseH (L z) (R z)
    simpa [term] using h.1
  have darkTerm (z : Nat) : ¬ CanLam (term u v w z) := by
    have h := Ber.activeRow (F := G) uc vc wc stepH downH riseH (L z) (R z)
    simpa [term] using h.2.1
  have closedTerm (z : Nat) : (term u v w z).Closed := by
    have h := Ber.startClosed (uc.app (Coding.churchClosed (L z)))
      (vc.app (Coding.churchClosed (L z))) wc
    exact h.app (Realizer.ticks wc stepH (R z)).1
  let m : Degree.Bank :=
    ⟨term u v w,termP u v w,closedTerm,darkTerm⟩
  have obsTerm (X : T → Prop) (x : X ident) (z : Nat) :
      SA X (m.term z) ↔ bits D z := by
    have h := Ber.activeRow (F := G) uc vc wc stepH downH riseH (L z) (R z)
    change SA X (term u v w z) ↔ bits D z
    have obs : SA X (term u v w z) ↔ Ber.good (G (L z) (R z)) := by
      simpa [term] using h.2.2 X x
    exact obs.trans (goodEq z)
  have runTape (b e : Nat) :
      Ber.Tape (tape u v w b e) (fun t => m.term (pair (pair b e) t)) := by
    have cl : (Ber.build u v w (pair b e)).Closed := by
      exact Ber.startClosed (uc.app (Coding.churchClosed _))
        (vc.app (Coding.churchClosed _)) wc
    have h := Ber.streamTape cl wc stepH
    change Ber.Tape (Ber.stream (Ber.build u v w (pair b e)) w) (fun t =>
      term u v w (pair (pair b e) t))
    simpa [term] using h
  have sameBits (e t : Nat) :
      (bits D (pair (pair 0 e) t) ↔ bits D (pair (pair 1 e) t)) ↔
        ¬ UniqueRows.winner D (pair e t) := by
    simp [bits,candidate,UniqueRows.winner,UniqueRows.earlier]
  refine ⟨⟨m,tape u v w,tapeP u v w,bits D,topTerm,obsTerm,runTape,sameBits⟩,?_⟩
  exact bitsReduces a d

end TLCA18.Series
