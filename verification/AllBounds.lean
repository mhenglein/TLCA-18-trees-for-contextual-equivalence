import AllBoundsCycle
import TuringContrast

/-! Two uniform bounds on the degree spectrum. -/
namespace TLCA18.Spectrum
open Interaction T Coding Index Realizer Ber Oracle

/-- Indexing the first predicate of an arbitrary primitive recursive test. -/
theorem realGrid {t : Nat × Nat → Bool} (a : P t) :
    Real (fun x y => t (x,y)) := by
  obtain ⟨f,c,d⟩ := realTest (f := fun _ x y => t (x,y)) (a.comp P.self.snd)
  exact ⟨_,c.app (churchClosed 0),d (churchClosed 0) (numeral 0)⟩

def decision (X : T → Prop) := AtPair (NamedEquiv (SA X))

theorem programCodes (f s : T) :
    P (fun n => Index.pair (code (startA (f ⬝ church n) s)) (code (startB (f ⬝ church n) s))) := by
  have t := (P.const f).app churchP
  have u : P (fun n => firstWorker (f ⬝ church n) s) :=
    (((t.app (P.const _)).app (P.const _)).app (P.const _)).lam.lam.lam
  have v : P (fun n => secondWorker (f ⬝ church n) s) :=
    (((t.app (P.const _)).app (P.const _)).app (P.const _)).lam.lam.lam
  exact (((u.app u).app v).app (P.const (church 0))).encode.pairing
    (((v.app u).app v).app (P.const (church 0))).encode

/-- The same primitive recursive map works simultaneously for all X,
including non-computable, non-returning and empty parameters. -/
theorem uniformLower {S : Pred} (h : CE zero S) :
    ∃ m, PR m ∧ ∀ i, (read (L (m i)) : T).Closed ∧ (read (R (m i)) : T).Closed ∧
      ∀ X, S i ↔ decision X (m i) := by
  obtain ⟨t,d,e⟩ := ground h
  obtain ⟨f,a,r⟩ := realGrid d
  obtain ⟨s,b,u⟩ := Real.succ
  refine ⟨_,(programCodes f s).num,fun i => ?_⟩
  simp only [decision,AtPair,left,right,Index.recover]
  have c := a.app (churchClosed i)
  obtain ⟨w,z⟩ := workersClosed c b
  obtain ⟨yes,no⟩ := dichotomySearch c b (r (churchClosed i) (numeral i)) u
  refine ⟨((w.app w).app z).app (churchClosed 0),((z.app w).app z).app (churchClosed 0),
    fun X => (e i).trans ⟨fun hit C => ?_,fun eq => ?_⟩⟩
  · obtain ⟨l,k⟩ := yes hit
    exact ⟨Universal.backwards X k.red C,Universal.backwards X l.red C⟩
  · apply Classical.byContradiction
    intro miss
    obtain ⟨l,k⟩ := no miss
    have q := eq .hole
    simp only [Context.named,T.ren_id] at q
    obtain ⟨v,o,_⟩ := floor_iff.mp (q.mp ⟨_,.refl,.root l⟩)
    exact k (floor_iff.mpr ⟨v,o,fun _ _ => ⟨_,.refl,trivial⟩⟩)

theorem firstBound (X : T → Prop) : Reduces (jump zero) (decision X) := by
  obtain ⟨_,p,r⟩ := uniformLower (jumpCE zero)
  exact ofManyOne ⟨_,p.computable,fun i => (r i).2.2 X⟩

def Decides (x : T → Bool) :=
  Computable (fun n => code (x (read n)))

theorem decidableCE {x} (h : Decides x) : Enumerable (fun p => x p = true) := by
  obtain ⟨r,p,e⟩ := h
  refine ⟨fun t n => decide (r (Index.pair (code t) (Index.pair 1 n)) = 1),?_,fun t => ?_⟩
  · exact ((P.ofPR p).comp (P.self.fst.encode.pairing
      ((P.const 1).pairing P.self.snd))).test (P.const 1)
  · simpa only [Index.recover,codeBit,decide_eq_true_eq] using e (code t) 1

theorem fourthCE {S : Pred} (h : Pi₄ S) : CE third (neg S) := by
  obtain ⟨f,p,e⟩ := normal₄.mp h
  let V : Pred := fun n => ∀ j, ∃ k, ∀ l, (!(f (L n) (R n) j k l)) = true
  have v : Pi₃ V := by
    refine normal₃.mpr ⟨fun n j k l => !(f (L n) (R n) j k l),?_,fun _ => Iff.rfl⟩
    exact (apply₄ p P.self.fst.leftN P.self.fst.rightN P.self.snd.fst
      P.self.snd.snd.fst P.self.snd.snd.snd).neg
  have q := (complementCE v).leJump.2
  apply ce_iff.mpr
  apply (project (q := fun n i => neg (neg V) (Index.pair n i))
    ((ce_iff.mp q).comp (P.self.fst.pairing P.self.snd))).congr
  intro x
  simp [neg,V,e,accepts]

theorem upperCE {X} (d : Enumerable X) : CE third (neg (decision X)) :=
  fourthCE (enumerableUpper d P.self.leftN.decode P.self.rightN.decode)

theorem necessary {x} (h : Decides x) :
    Reduces (jump zero) (Degree.Problem x) ∧ CE third (neg (Degree.Problem x)) ∧
    Reduces (Degree.Problem x) (jump third) := by
  have r := upperCE (decidableCE h)
  have y : neg (neg (Degree.Problem x)) = Degree.Problem x := by funext n; simp [neg]
  exact ⟨firstBound _,r,y ▸ r.leJump.flip⟩

theorem fourthNormal {S : Pred} (h : CE third S) : Pi₄ (neg S) := by
  obtain ⟨V,d,e⟩ := lower h (jumpCE second)
  obtain ⟨f,p,r⟩ := normal₃.mp (sigmaThree d)
  refine normal₄.mpr ⟨fun x i j k l => !(f (Index.pair x i) j k l),?_,fun x => ?_⟩
  · exact (p.applyAt (P.self.fst.pairing P.self.snd.fst) P.self.snd.snd.fst
      P.self.snd.snd.snd.fst P.self.snd.snd.snd.snd).neg
  · have u (n) : ¬ V n ↔ Levels.TrueRows (f n) := r n
    simp only [neg,e,u,Levels.TrueRows,accepts]
    simp

theorem atFourth :
    let high := decision (fun p => p = ident)
    Reduces high (jump third) ∧ Reduces (jump third) high := by
  have w := identityComplete.2
  have a := (fourthCE w.1).leJump.flip
  have b := (ofManyOne (w.2 _ (fourthNormal (jumpCE third)))).flip
  have z (D) : neg (neg D) = D := by funext n; simp [neg]
  rw [z] at a b
  exact ⟨a,b⟩

end TLCA18.Spectrum
