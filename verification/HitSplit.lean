import HitColor
import MixedProjection

/-! Spread every witness across every infinite c.e. restriction.
For finite restrictions, certify a bound and test only that prefix. -/
namespace TLCA18.Hits
open Index Oracle Divergent Generic

def Recolor (U : Pred) : Pred :=
  fun n => U (pair (L n) (Color (R n)))

def Filtered (V F : Pred) :=
  ∀ W : Pred, CE zero W →
    Reduces (fun x => ∃ k, W (pair x k) ∧ V (pair (L x) k)) F

variable {B F U W : Pred}

theorem recolorCE (h : Reduces first B) (a : CE B U) : CE B (Recolor U) := by
  have w : Semi B (fun z : Nat × Word => word zero (R z.1 + 1) = z.2) :=
    ((wordCost zero).change h).comp ((P.self.fst.rightN.plus (P.const 1)).mk P.self.snd)
  have t : P (fun z : Nat × Word => pair (L z.1) (lookup z.2 (R z.1))) :=
    P.self.fst.leftN.pairing (lookupP P.self.snd P.self.fst.rightN)
  apply ce_iff.mpr
  apply (someCode (r := fun n v => word zero (R n + 1) = v ∧
    U (pair (L n) (lookup v (R n)))) (w.and ((ce_iff.mp a).comp t))).congr
  intro n
  exact ⟨fun ⟨_,rfl,g⟩ => g,fun g => ⟨_,rfl,g⟩⟩

def TailAt (W : Pred) (z : Nat) :=
  ∃ k, R z ≤ k ∧ W (pair (L z) k)

theorem tailCE (w : CE zero W) : CE zero (TailAt W) := by
  have ge : Semi zero (fun z : Nat × Nat => R z.1 ≤ z.2) :=
    (basic (P.self.snd.mem P.self.fst.rightN.range).neg).congr (fun z => by simp)
  exact ce_iff.mpr (project (q := fun z k => R z ≤ k ∧ W (pair (L z) k))
    (ge.and ((ce_iff.mp w).comp (P.self.fst.leftN.pairing P.self.snd))))

/-- Do not ask whether W is finite. Guess a bound and use the first
jump to reject a proposed bound if any later position appears. -/
theorem filtered (h : Reduces first F) (u : Reduces U F)
    (p : ∀ i, F i ↔ ∃ j, U (pair i j)) : Filtered (Recolor U) F := by
  intro W w
  let Q : Pred := fun x => ∃ k, W (pair x k) ∧ Recolor U (pair (L x) k)
  have t := w.leJump.trans h
  have v : Reduces (Recolor U) F := ⟨recolorCE h u.1,recolorCE h u.2⟩
  have a : P (fun z : Nat × Nat => pair z.1 z.2) := P.self.fst.pairing P.self.snd
  have b : P (fun z : Nat × Nat => pair (L z.1) z.2) := P.self.fst.leftN.pairing P.self.snd
  have pos : Semi F Q := project (q := fun x k =>
    W (pair x k) ∧ Recolor U (pair (L x) k))
    (((ce_iff.mp t.1).comp a).and ((ce_iff.mp v.1).comp b))
  have bound : Semi F (fun z : Nat × Nat => ¬ TailAt W (pair z.1 z.2)) :=
    (ce_iff.mp ((tailCE w).leJump.trans h).2).comp a
  have miss : Semi F (fun z : Nat × Nat =>
      ∀ k, k < z.2 → ¬ W (pair z.1 k) ∨ ¬ Recolor U (pair (L z.1) k)) :=
    bounded (q := fun z k => ¬ W (pair z.1 k) ∨ ¬ Recolor U (pair (L z.1) k))
      P.self.snd ((((ce_iff.mp t.2).comp a).or ((ce_iff.mp v.2).comp b)).comp
        (P.self.fst.fst.mk P.self.snd))
  have cert := project (q := fun x r => ¬ TailAt W (pair x r) ∧
    ∀ k, k < r → ¬ W (pair x k) ∨ ¬ Recolor U (pair (L x) k)) (bound.and miss)
  have empty := (ce_iff.mp (Reduces.refl F).2).comp P.self.leftN
  refine ⟨ce_iff.mpr pos,ce_iff.mpr ((empty.or cert).congr ?_)⟩
  intro x
  constructor
  · rintro (no|⟨r,z,d⟩) ⟨k,wk,hk⟩
    · exact no ((p _).mpr ⟨Color k,by simpa [Recolor] using hk⟩)
    · by_cases lt : k < r
      · exact (d k lt).elim (fun e => e wk) (fun e => e hk)
      · exact z (by simpa [TailAt] using
          (show ∃ j, r ≤ j ∧ W (pair x j) from ⟨k,Nat.le_of_not_lt lt,wk⟩))
  · intro no
    by_cases f : F (L x)
    · right
      have endAt : ∃ r, ¬ TailAt W (pair x r) := by
        apply Classical.byContradiction
        intro unbounded
        have inf : InfiniteAt (fun k => W (pair x k)) := by
          intro r
          have m : TailAt W (pair x r) :=
            Classical.byContradiction fun c => unbounded ⟨r,c⟩
          simpa [TailAt] using m
        have part : CE zero (fun k => W (pair x k)) :=
          ce_iff.mpr ((ce_iff.mp w).comp ((P.const x).pairing P.self))
        obtain ⟨j,g⟩ := (p _).mp f
        obtain ⟨k,wk,ck⟩ := color_hits part inf j
        exact no ⟨k,wk,by simpa [Recolor,ck] using g⟩
      obtain ⟨r,z⟩ := endAt
      refine ⟨r,z,fun k _ => ?_⟩
      by_cases wk : W (pair x k)
      · exact .inr fun g => no ⟨k,wk,g⟩
      · exact .inl wk
    · exact .inl f

theorem split (h : Mixed.PureProjection F) :
    ∃ V, Difference second V ∧
      (∀ i, F i ↔ ∃ k, V (pair i k)) ∧ Filtered V F := by
  obtain ⟨a,U,⟨A,D,b,c,g⟩,u,p⟩ := h
  have j := (jumpStrict first).1
  refine ⟨Recolor U,⟨Recolor A,Recolor D,recolorCE j b,recolorCE j c,
    fun n => g _⟩,fun i => ?_,filtered a u p⟩
  constructor
  · intro fi
    obtain ⟨m,y⟩ := (p i).mp fi
    have all : CE zero (fun _ : Nat => True) :=
      ce_iff.mpr ((basic (P.const true)).congr (fun _ => by simp))
    obtain ⟨k,_,hk⟩ := color_hits all (fun b => ⟨b,Nat.le_refl _,trivial⟩) m
    exact ⟨k,by simpa [Recolor,hk] using y⟩
  · rintro ⟨k,y⟩
    exact (p i).mpr ⟨Color k,by simpa [Recolor] using y⟩

end TLCA18.Hits
