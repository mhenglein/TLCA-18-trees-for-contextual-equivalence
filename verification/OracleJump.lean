import OracleOrder

/-! The universal positive computation problem. Program e accepts input x
if it accepts some finite prefix of the oracle on x. This is a halting
presentation of the jump, with program and input coded together. -/
namespace TLCA18.Oracle
open Index

variable {A B D : Pred}

def universalTest (p : Nat × List Nat × Nat) :=
  decide (sim (L p.1) (pair (R p.1) (code p.2.1)) p.2.2 = 2)

theorem universalP : P universalTest :=
  (programs.simulate P.self.fst.leftN (P.self.fst.rightN.pairing P.self.snd.fst.encode)
    P.self.snd.snd).test (P.const 2)

theorem jumpCE (B : Pred) : CE B (jump B) :=
  ⟨_,universalP,fun x => by simp [jump,accept,universalTest]⟩

theorem compile {f : Test Nat} (h : P f) :
    ∃ e, ∀ B x, (∃ k, f (x,prefixOf B k) = true) ↔ accept B e x := by
  obtain ⟨e,t⟩ := (computes_iff _).mp h.unary.computable
  have run (x : Nat) (l : List Nat) : Run e (pair x (code l)) (code (f (x,l))) := by
    change Run e (code (x,l)) _
    simpa only [recover] using t (code (x,l))
  refine ⟨e,fun B x => ⟨?_,?_⟩⟩
  · rintro ⟨k,u⟩
    have w := run x (prefixOf B k)
    rw [u] at w
    exact ⟨k,exactRun.mpr w⟩
  · rintro ⟨k,s,y⟩
    have w : Run e (pair x (code (prefixOf B k))) 1 := exactRun.mp ⟨s,y⟩
    exact ⟨k,(codeBit _).mp (deterministic (run _ _) w)⟩

theorem index (a : CE B A) : ∃ e, ∀ x, A x ↔ accept B e x := by
  obtain ⟨f,h,v,r⟩ := ce_iff.mp a
  obtain ⟨e,z⟩ := compile h
  refine ⟨e,fun x => Iff.trans ?_ (z B x)⟩
  constructor
  · intro u
    obtain ⟨k,w⟩ := r x u
    exact ⟨k,w k (Nat.le_refl _)⟩
  · rintro ⟨k,u⟩; exact v x k u

theorem CE.leJump (a : CE B A) : Reduces A (jump B) := by
  obtain ⟨e,v⟩ := index a
  exact (Reduces.refl _).pre ((P.const e).pairing P.self) (by simp [jump,v])

theorem jumpStrict (B : Pred) : Strict B (jump B) := by
  refine ⟨(Reduces.refl B).1.leJump,fun d => ?_⟩
  obtain ⟨e,h⟩ := index (ce_iff.mpr ((ce_iff.mp d.2).comp (P.self.pairing P.self)))
  have k : ¬ accept B e e ↔ accept B e e := by simpa [neg,jump] using h e
  exact (fun a => a (k.mp a)) (fun w => k.mpr w w)

theorem ofManyOne (h : ManyOne A D) : Reduces A D := by
  obtain ⟨f,⟨r,p,c⟩,g⟩ := h
  have pre {Q : Pred} (a : CE D Q) : CE D (fun x => Q (f x)) := by
    apply ce_iff.mpr
    have eq : Semi D (fun z : Nat × Nat => f z.1 = z.2) := by
      apply (project (q := fun (z : Nat × Nat) i => r (pair z.1 (pair z.2 i)) = 1) ?_).congr
      · exact fun z => (c z.1 z.2).symm
      · apply Semi.congr (basic (B := D) (((P.ofPR p).comp
          (P.self.fst.fst.pairing (P.self.fst.snd.pairing P.self.snd))).test (P.const 1)))
        simp
    exact (project (q := fun x y => f x = y ∧ Q y)
      (eq.and ((ce_iff.mp a).comp P.self.snd))).congr (by simp)
  have w : A = fun n => D (f n) := funext fun x => propext (g x)
  rw [w]
  exact ⟨pre (Reduces.refl D).1,pre (Reduces.refl D).2⟩

/-- The two opposing diagonalizations yield a strict intermediate degree. -/
theorem between (a : CE B A) (d : CE B D)
    (left : ∀ e, ¬ ∀ x, ¬ A x ↔ accept (plus B D) e x)
    (right : ∀ e, ¬ ∀ x, ¬ D x ↔ accept (plus B A) e x) :
    CE B (plus B A) ∧ Strict B (plus B A) ∧ Strict (plus B A) (jump B) := by
  have c := (Reduces.refl B).1.combine a
  refine ⟨c,⟨leftJoin _ _,fun h => ?_⟩,c.leJump,fun h => ?_⟩
  · have w := ((rightJoin _ _).trans h).trans (leftJoin B D)
    obtain ⟨e,p⟩ := index w.2
    exact left e p
  · obtain ⟨e,p⟩ := index (d.leJump.trans h).2
    exact right e p

end TLCA18.Oracle
