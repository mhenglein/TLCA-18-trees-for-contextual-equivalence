import MarkExposure

/-! A Sigma-3 predicate can be written into the marked bank using the
    active-row machine from C022.  The auxiliary matrix ignores the machine's row index and
    negates the original Pi-3 matrix, so `good` is exactly the source set. -/
namespace TLCA18.Degree
open Interaction T Index Ber Complexity Realizer Coding Levels

def markMatrix (F : Nat → Input) : Ber.Matrix₄ := fun e _ =>
  fun i j k => !(F e i j k)

theorem markMatrixP {F : Nat → Input} (h : MatrixPR F) :
    Ber.TablePR (markMatrix F) := by
  unfold Ber.TablePR markMatrix
  exact (h.applyAt (α := Ber.Five) P.self.fst P.self.snd.snd.fst
    P.self.snd.snd.snd.fst P.self.snd.snd.snd.snd).neg

theorem markGood {F : Nat → Input} {n : Nat} :
    Ber.good (markMatrix F n 0) ↔ ¬ Levels.TrueRows (F n) := by
  unfold Ber.good markMatrix Levels.TrueRows
  simp only [Bool.not_eq_true']
  constructor
  · rintro ⟨i,h⟩ all
    obtain ⟨k,all_k⟩ := all i
    obtain ⟨l,hl⟩ := h k
    exact Bool.false_ne_true (hl.symm.trans (all_k l))
  · intro h
    apply Classical.byContradiction
    intro bad
    apply h
    intro i
    apply Classical.byContradiction
    intro fail
    apply bad
    refine ⟨i,fun j => ?_⟩
    apply Classical.byContradiction
    intro fail'
    apply fail
    refine ⟨j,fun k => ?_⟩
    cases e : F n i j k with
    | false => exact (fail' ⟨k,e⟩).elim
    | true => rfl

/-! The active-row term is primitive recursive in its source index. -/
theorem buildP (f g s : T) : P (Ber.build f g s) := by
  have tag (t) := (((P.const t).app Ber.churchP).app (P.const (T.var 1))).app
    (P.const (T.var 0))
  have run : P (fun e => Ber.driver (f ⬝ Coding.church e) (g ⬝ Coding.church e) s) :=
    (((tag f).app (P.const Realizer.fstK)).app
      (((tag g).app (P.const Ber.addI)).app (P.const _))).lam.lam.lam
  exact ((((run.app run).app (P.const _)).app (P.const _)).app (P.const _)).lam

theorem tickP (s : T) : P (fun _ : Nat => Realizer.tick s 0) := P.const _

def markTerm (f g s : T) (n : Nat) := Ber.build f g s n ⬝ Realizer.tick s 0

theorem markTermP (f g s : T) : P (markTerm f g s) :=
  (buildP f g s).app (tickP s)

theorem markTermClosed (a : f.Closed) (b : g.Closed) (c : s.Closed)
    (u : holds Nat.succ s) (n : Nat) :
    (markTerm f g s n).Closed := by
  unfold markTerm
  exact (Ber.startClosed (a.app (Coding.churchClosed n))
    (b.app (Coding.churchClosed n)) c).app (Realizer.ticks c u 0).1

def markFamily (f g s : T) (n : Nat) :=
  if decide (n = 0) then loop else markTerm f g s (n-1)

theorem markFamilyP (f g s : T) : P (markFamily f g s) := by
  exact (P.self.test (P.const 0)).select (P.const _)
    ((markTermP f g s).comp (P.self.minus (P.const 1)))

/-! The active-row machine is dark and closed at every positive entry. -/
theorem markFamilyFacts (a : f.Closed) (b : g.Closed) (c : s.Closed)
    (u : holds Nat.succ s)
    (downH : holds (fun e i => Ber.down (Ber.depth (markMatrix F e i))) f)
    (riseH : holds (fun e i => Ber.rise (Ber.depth (markMatrix F e i))) g) (n : Nat) :
    (markFamily f g s n).Closed ∧ ¬ CanLam (markFamily f g s n) := by
  unfold markFamily
  split
  · exact ⟨loop_closed,loop_root.noLam⟩
  · exact ⟨markTermClosed a b c u (n-1),
      (Ber.activeRow a b c u downH riseH (n-1) 0).2.1⟩

/-! Every Sigma-3 set is the sequence of marked answers of one primitive-recursive
    bank.  The zeroth entry is the divergent control term; positive entries
    are the active-row machines for the complemented source matrix. -/
theorem markBankBits {S : Nat → Prop}
    (h : Index.Pi₃ (fun n => ¬ S n)) :
    ∃ m : Bank, m.term 0 = loop ∧
      ∀ n, MarkAnswer m (m.term (n+1)) ↔ S n := by
  obtain ⟨F,hF,k⟩ := Index.normal₃.mp h
  let G : Ber.Matrix₄ := markMatrix F
  have hG : Ber.TablePR G := by
    exact markMatrixP hF
  obtain ⟨f,a,downH⟩ := Ber.realTriple
    (f := fun n i => Ber.down (Ber.depth (G n i))) (Ber.downP hG)
  obtain ⟨g,b,riseH⟩ := Ber.realTriple
    (f := fun n i => Ber.rise (Ber.depth (G n i))) (Ber.riseP hG)
  obtain ⟨s,c,u⟩ := Realizer.Real.succ
  have ok (n : Nat) : (markFamily f g s n).Closed ∧
      ¬ CanLam (markFamily f g s n) := by
    exact markFamilyFacts (F := F) a b c u downH riseH n
  let m : Bank :=
    ⟨markFamily f g s, markFamilyP f g s,
      fun n => (ok n).1, fun n => (ok n).2⟩
  refine ⟨m, ?_, ?_⟩
  · rfl
  · intro n
    have row : MarkAnswer m (markTerm f g s n) ↔ Ber.good (G n 0) := by
      simpa [markTerm] using
        (Ber.activeRow a b c u downH riseH n 0).2.2 _
          (markSet.identity_mem m)
    have complement : (¬ Levels.TrueRows (F n)) ↔ S n := by
      constructor
      · intro no
        exact Classical.byContradiction (fun notS => no ((k n).mp notS))
      · intro yes no
        exact (k n).mpr no yes
    have eqFam : m.term (n+1) = markTerm f g s n := by
      change markFamily f g s (n+1) = markTerm f g s n
      simp [markFamily]
    rw [eqFam]
    exact row.trans ((markGood (F := F) (n := n)).trans complement)

end TLCA18.Degree
