import Interaction
import Universal
import Finite
import Classification
import ConsequencesX
import Labels
import Recognition
import Complexity
import Upper
import Levels
import Diagonal
import Coding
import Sites
import Branches
import UnboundedSearch
import Basis
import Effective
import Kleene
import Comparison
import GenericCover
import SeriesControls
import PairedDegree
import TaggedControls
import MixedControls
import HitResult

namespace TLCA18
open Interaction
/-- Ordinary finite beta steps in every position. -/
def success (P : T → Prop) (t : T) := ∃ u, Steps Beta t u ∧ P u

def agrees (P : T → Prop) (M N : T) :=
  ∀ C : Context, success P (C.named M id) ↔ success P (C.named N id)

theorem compare (P : T → Prop) (M N : T) :
    agrees P M N ↔ NamedEquiv (Reaches P) M N := by
  simp only [agrees, success, NamedEquiv, Reaches, reduction]

theorem weak (M N : T) :
    agrees WeakForm M N ↔ response .weak M = response .weak N :=
  (compare _ M N).trans (Interaction.main .weak M N)

theorem top (M N : T) :
    agrees TopForm M N ↔ response .top M = response .top N :=
  (compare _ M N).trans (Interaction.main .top M N)

theorem strong (M N : T) :
    agrees (Active (fun _ => True)) M N ↔ response .strong M = response .strong N :=
  (compare _ M N).trans (Interaction.main .strong M N)

theorem relative (X : T → Prop) (M N : T) :
    agrees (Active X) M N ↔ response (.active X) M = response (.active X) N :=
  (compare _ M N).trans (Interaction.main (.active X) M N)

theorem head (M N : T) :
    agrees HeadForm M N ↔ response .head M = response .head N :=
  (compare _ M N).trans (Interaction.main .head M N)

/-- A difference at one finite address suffices, even for arbitrary X. -/
theorem separator (m : Mode) (M N : T) (w : List Answer)
    (diff : response m M w ≠ response m N w) :
    ∃ C : Context, ¬ (m.obs (C.named M id) ↔ m.obs (C.named N id)) := by
  apply Classical.byContradiction
  intro h
  exact diff (congrFun ((Interaction.main m M N).mp
    (fun C => Classical.byContradiction fun ne => h ⟨C,ne⟩)) w)

/-- Every mode accepts one closed input and rejects another. -/
theorem nontrivial (m : Mode) : response m m.good ≠ response m m.bad := by
  intro h
  have e := (Interaction.main m _ _).mpr h .hole
  simp only [Context.named, T.ren_id] at e
  exact m.probes.2.2.2 (e.mp m.probes.2.2.1)

/-- Both sides see name 7. Name 3 remains free through two binders. -/
theorem capture :
    (Context.bind 7 (.bind 7 (.left .hole (.var 7)))).named
      (.app (.var 7) (.var 3)) id =
    .lam (.lam (.app (.app (.var 0) (.var 5)) (.var 0))) := by rfl

theorem parameter :
    Red (ident ⬝ ident) ident ∧
      ¬ agrees (Active (· = ident ⬝ ident)) (ident ⬝ ident) ident :=
  ⟨redex_parameter.1, fun h => redex_parameter.2 ((relative _ _ _).mp h)⟩

/-- The recovery criterion using only ordinary beta steps in the statement of recovery. -/
theorem recovery (X : T → Prop) :
    (∀ M N, agrees (Active X) M N ↔ ∃ t, Steps Beta M t ∧ Steps Beta N t) ↔
      Classification.Returns X ∧ Classification.Separates X := by
  simp only [compare,← reduction]
  exact Classification.classify X

/-- A natural number is a yes instance exactly when its program always
returns a bit and the fourth observation recovers ordinary beta conversion
on all finite terms in the original capturing contexts. -/
theorem index_complete :
    Index.Complete₃ (fun e => (∀ x, Index.Run e x 0 ∨ Index.Run e x 1) ∧
      ∀ M N, agrees (Active (fun p => Index.Run e (Index.serial p) 1)) M N ↔
        ∃ t, Steps Beta M t ∧ Steps Beta N t) := by
  have h (e : Nat) : Index.RecoversAt e =
      ((∀ x, Index.Run e x 0 ∨ Index.Run e x 1) ∧
       ∀ M N, agrees (Active (fun p => Index.Run e (Index.serial p) 1)) M N ↔
         ∃ t, Steps Beta M t ∧ Steps Beta N t) := by
    rw [recovery]
    exact congrArg (And (Index.BooleanIndex e)) (propext (Classification.classify _))
  exact congrArg Index.Complete₃ (funext h) ▸ Index.recovery_complete

/-- Same classification with matrices and reductions defined directly by
the rules for partial recursive functions, including minimization. -/
theorem classical_index_complete :
    Index.Kleene.Complete₃ (fun e => (∀ x, Index.Run e x 0 ∨ Index.Run e x 1) ∧
      ∀ M N, agrees (Active (fun p => Index.Run e (Index.serial p) 1)) M N ↔
        ∃ t, Steps Beta M t ∧ Steps Beta N t) := by
  rw [Index.Kleene.eq₃]
  exact index_complete

/-- The decision problem on all codes, using ordinary beta and named capture. -/
def agreementAt (x : T → Bool) :=
  Ber.AtPair (agrees (Active (fun t => x t = true)))

theorem agreement_eq (x : T → Bool) :
    agreementAt x = Degree.Problem x ∧
    agreementAt x = Ber.AtPair (Ber.treeEq (.active (fun t => x t = true))) := by
  constructor
  · exact funext fun _ => propext (compare _ _ _)
  · exact funext fun _ => propext (relative _ _ _)

/-- All three degrees are realized by decidable relative observations.
The middle problem and its complement are both at most Π₃. -/
theorem intermediate :
    ∃ x y : T → Bool, Index.P x ∧ Index.P y ∧
      Index.Kleene.Complete₂ (agreementAt x) ∧
      Degree.Strict (agreementAt x) (agreementAt y) ∧
      Degree.Strict (agreementAt y) (agreementAt (fun _ => false)) ∧
      Index.Kleene.Complete₃ (agreementAt (fun _ => false)) ∧
      Index.Pi₃ (agreementAt y) ∧ Index.Pi₃ (Degree.negation (agreementAt y)) := by
  obtain ⟨x,y,a,b,h,_,_,k⟩ := Degree.threeParameters
  obtain ⟨z,p,c,d,e⟩ := Degree.intermediate
  obtain ⟨i,j⟩ := e _ _ h k
  refine ⟨x,z,a,p,?_⟩
  rw [Index.Kleene.eq₂,Index.Kleene.eq₃,(agreement_eq x).1,(agreement_eq z).1,
    (agreement_eq (fun _ => false)).1]
  exact ⟨h,i,j,k,c,d⟩

/-- The middle many-one example computes exactly the second jump. -/
theorem manyOneContrast :
    ∃ x y : T → Bool, Index.P x ∧ Index.P y ∧
      Index.Kleene.Complete₂ (agreementAt x) ∧
      Degree.Strict (agreementAt x) (agreementAt y) ∧
      Degree.Strict (agreementAt y) (agreementAt (fun _ => false)) ∧
      Index.Kleene.Complete₃ (agreementAt (fun _ => false)) ∧
      Oracle.Adaptive Oracle.second (agreementAt y) ∧
      Oracle.Adaptive (agreementAt y) Oracle.second := by
  obtain ⟨x,y,a,b,c,d,e,f,g,h⟩ := intermediate
  refine ⟨x,y,a,b,c,d,e,f,?_⟩
  simp only [Oracle.adaptive_iff]
  rw [Index.Kleene.eq₂] at c
  exact Oracle.doubleBound c d.1 g h

/-- Realization up to Turing equivalence, with one many-one direction. -/
theorem realizeDegree {S : Nat → Prop} (h : Index.Pi₃ (fun n => ¬ S n))
    (d : Oracle.Adaptive Oracle.second S) :
    ∃ x : T → Bool, Index.P x ∧ Index.ManyOne S (agreementAt x) ∧
      Oracle.Adaptive (agreementAt x) S := by
  obtain ⟨x,a,b,c⟩ := PathOracle.realize h (Oracle.adaptive_iff.mp d)
  refine ⟨x,a,?_⟩
  rw [(agreement_eq x).1,Oracle.adaptive_iff]
  exact ⟨b,c⟩

/-- Both strict inequalities use arbitrary adaptive oracle decisions.
The single parameter is fixed before either reduction. -/
theorem turingIntermediate :
    ∃ x : T → Bool, Index.P x ∧
      Oracle.Adaptive Oracle.second (agreementAt x) ∧
      ¬ Oracle.Adaptive (agreementAt x) Oracle.second ∧
      Oracle.Adaptive (agreementAt x) Oracle.third ∧
      ¬ Oracle.Adaptive Oracle.third (agreementAt x) := by
  obtain ⟨x,h,⟨a,b⟩,c,d⟩ := PathOracle.middle
  refine ⟨x,h,?_⟩
  simp only [(agreement_eq x).1,Oracle.adaptive_iff]
  exact ⟨a,b,c,d⟩

theorem turingIncomparable :
    ∃ x y : T → Bool, Index.P x ∧ Index.P y ∧
      PathOracle.Inside (agreementAt x) ∧ PathOracle.Inside (agreementAt y) ∧
      ¬ Oracle.Adaptive (agreementAt x) (agreementAt y) ∧
      ¬ Oracle.Adaptive (agreementAt y) (agreementAt x) := by
  obtain ⟨x,y,a,b,h⟩ := PathOracle.incomparable
  refine ⟨x,y,a,b,?_⟩
  simp only [(agreement_eq x).1,(agreement_eq y).1,Oracle.adaptive_iff]
  exact h

/-- The first jump reduces to every comparison, independently of X. -/
theorem universalFirst (X : T → Prop) :
    Oracle.Adaptive (Oracle.jump Oracle.zero) (Ber.AtPair (agrees (Active X))) := by
  have h : agrees (Active X) = NamedEquiv (SA X) :=
    funext fun _ => funext fun _ => propext (compare _ _ _)
  rw [h,Oracle.adaptive_iff]
  exact Spectrum.firstBound X

/-- Full computable membership, with no time bound or stability condition. -/
theorem spectrumBounds (x : T → Bool)
    (h : Index.Computable (fun n => Index.code (x (Index.read n)))) :
    Oracle.Adaptive (Oracle.jump Oracle.zero) (agreementAt x) ∧
    Oracle.CE Oracle.third (Oracle.neg (agreementAt x)) ∧
    Oracle.Adaptive (agreementAt x) (Oracle.jump Oracle.third) := by
  simp only [(agreement_eq x).1,Oracle.adaptive_iff]
  exact Spectrum.necessary h

theorem spectrumEndpoints :
    (∃ x, Index.P x ∧ Oracle.Adaptive (Oracle.jump Oracle.zero) (agreementAt x) ∧
      Oracle.Adaptive (agreementAt x) (Oracle.jump Oracle.zero)) ∧
    (let y := fun p : T => decide (p = ident)
     Index.P y ∧ Oracle.Adaptive (agreementAt y) (Oracle.jump Oracle.third) ∧
       Oracle.Adaptive (Oracle.jump Oracle.third) (agreementAt y)) := by
  obtain ⟨x,h,d,e⟩ := Paired.belowSecond (Oracle.Reduces.refl (Oracle.jump Oracle.zero)).1 (Oracle.Reduces.refl _)
  constructor
  · refine ⟨x,h,?_⟩
    simp only [(agreement_eq x).1,Oracle.adaptive_iff]
    exact ⟨d,e⟩
  · refine ⟨Index.P.self.test (Index.P.const ident),?_⟩
    have z : agreementAt (fun p => decide (p = ident)) = Spectrum.decision (fun p => p = ident) := by
      rw [(agreement_eq _).1]
      simp only [Degree.Problem,Spectrum.relation,Spectrum.decision,decide_eq_true_eq]
    simp only [z,Oracle.adaptive_iff]
    exact Spectrum.atFourth

/-- Every degree enumerable in and computing the first jump occurs. -/
theorem realizeFirst {S : Nat → Prop} (h : Oracle.CE (Oracle.jump Oracle.zero) S)
    (d : Oracle.Adaptive (Oracle.jump Oracle.zero) S) :
    ∃ x : T → Bool, Index.P x ∧ Oracle.Adaptive S (agreementAt x) ∧
      Oracle.Adaptive (agreementAt x) S := by
  obtain ⟨x,a,b,c⟩ := Paired.belowSecond h (Oracle.adaptive_iff.mp d)
  refine ⟨x,a,?_⟩
  simp only [(agreement_eq x).1,Oracle.adaptive_iff]
  exact ⟨b,c⟩

theorem firstIncomparable :
    ∃ x y : T → Bool, Index.P x ∧ Index.P y ∧
      Paired.Inside (agreementAt x) ∧ Paired.Inside (agreementAt y) ∧
      ¬ Oracle.Adaptive (agreementAt x) (agreementAt y) ∧
      ¬ Oracle.Adaptive (agreementAt y) (agreementAt x) := by
  obtain ⟨x,y,a,b,h⟩ := Paired.incomparable
  refine ⟨x,y,a,b,?_⟩
  simp only [(agreement_eq x).1,(agreement_eq y).1,Oracle.adaptive_iff]
  exact h

/-- A necessary computability-theoretic condition on disagreement. -/
theorem projectionBound {x : T → Bool}
    (h : Index.Computable (fun n => Index.code (x (Index.read n)))) :
    Divergent.Projects (Oracle.neg (agreementAt x)) := by
  rw [(agreement_eq x).1]
  exact Divergent.projects (Spectrum.decidableCE h)

/-- Each realizable degree outside the lower cone of the second jump
computes a difference of two sets c.e. in that jump which escapes it too. -/
theorem lowerDifference {x : T → Bool}
    (h : Index.Computable (fun n => Index.code (x (Index.read n))))
    (d : ¬ Oracle.Adaptive (agreementAt x) Oracle.second) :
    ∃ U, Divergent.Difference Oracle.second U ∧ Oracle.Adaptive U (agreementAt x) ∧
      ¬ Oracle.Adaptive U Oracle.second := by
  have w : ¬ Oracle.Reduces (Oracle.neg (agreementAt x)) Oracle.second := by
    intro a
    apply d
    apply Oracle.adaptive_iff.mpr
    have k := a.flip
    rwa [Divergent.doubleNeg] at k
  obtain ⟨U,u,r,t⟩ := (projectionBound h).below w
  exact ⟨U,u,Oracle.adaptive_iff.mpr (r.trans (Oracle.Reduces.refl _).flip),
    fun g => t (Oracle.adaptive_iff.mp g)⟩

/-- The sharp bounds are insufficient. The interval from the second
to the third jump contains a degree absent even for enumerable X. -/
theorem excludedDegree :
    ∃ S, Oracle.Adaptive Oracle.second S ∧ ¬ Oracle.Adaptive S Oracle.second ∧
      Oracle.Adaptive S Oracle.third ∧ ¬ Oracle.Adaptive Oracle.third S ∧
      ∀ X : T → Prop, Ber.Enumerable X →
        ¬ (Oracle.Adaptive (Ber.AtPair (agrees (Active X))) S ∧
          Oracle.Adaptive S (Ber.AtPair (agrees (Active X)))) := by
  have ⟨⟨a,b⟩,u,v⟩ := Generic.interval Oracle.second
  simp only [Oracle.adaptive_iff]
  refine ⟨_,a,b,u,v,fun X d z => ?_⟩
  have h : agrees (Active X) = NamedEquiv (SA X) :=
    funext fun _ => funext fun _ => propext (compare _ _ _)
  rw [h] at z
  exact Generic.exclude (Divergent.projects d) ⟨z.1.flip,z.2.trans (by
    have k := (Oracle.Reduces.refl (Oracle.neg (Spectrum.decision X))).flip
    rwa [Divergent.doubleNeg] at k)⟩

/-- Numerical equivalences for the projection restriction. These do
not assert that a parameter can realize every such degree. -/
theorem projectionForms {F : Oracle.Pred} (d : Oracle.Adaptive Oracle.second F) :
    (Divergent.Projects F ↔ UniqueRows.Single Oracle.second F) ∧
    (Divergent.Projects F ↔
      ∃ G, Oracle.Adaptive Oracle.second G ∧ Oracle.CE Oracle.second G ∧
        Oracle.Adaptive G F ∧ Oracle.CE G F) := by
  have b := Oracle.adaptive_iff.mp d
  refine ⟨UniqueRows.singleIff b,?_⟩
  simp only [Oracle.adaptive_iff]
  exact UniqueRows.twoStepsIff b

/-- Disagreement is enumerable in a lower oracle which is itself
enumerable in the second jump. No relation between the two enumerations
is assumed beyond the reductions in the conclusion. -/
theorem twoEnumerations {x : T → Bool}
    (h : Index.Computable (fun n => Index.code (x (Index.read n))))
    (d : Oracle.Adaptive Oracle.second (agreementAt x)) :
    ∃ G, Oracle.Adaptive Oracle.second G ∧ Oracle.CE Oracle.second G ∧
      Oracle.Adaptive G (agreementAt x) ∧ Oracle.CE G (Oracle.neg (agreementAt x)) := by
  have a := (Oracle.Reduces.refl (agreementAt x)).flip
  have b := (Oracle.Reduces.refl (Oracle.neg (agreementAt x))).flip
  rw [Divergent.doubleNeg] at b
  obtain ⟨G,i,e,r,t⟩ := (UniqueRows.twoStepsIff
    ((Oracle.adaptive_iff.mp d).trans b)).mp (projectionBound h)
  exact ⟨G,Oracle.adaptive_iff.mpr i,e,Oracle.adaptive_iff.mpr (r.trans a),t⟩


/-- Realization is by a primitive recursive parameter. The given
representative maps many-one to disagreement, on closed tape pairs. -/
theorem realizeTwoSteps {F : Oracle.Pred}
    (h : ∃ G, Oracle.Adaptive Oracle.second G ∧ Oracle.CE Oracle.second G ∧
      Oracle.Adaptive G F ∧ Oracle.CE G F) :
    ∃ x : T → Bool, Index.P x ∧ Index.ManyOne F (Oracle.neg (agreementAt x)) ∧
      Oracle.Adaptive F (agreementAt x) ∧ Oracle.Adaptive (agreementAt x) F := by
  simp only [Oracle.adaptive_iff] at h ⊢
  obtain ⟨x,a,m,b⟩ := Series.realize h
  refine ⟨x,a,?_⟩
  rw [(agreement_eq x).1]
  exact ⟨m,(Oracle.ofManyOne m).trans (Oracle.Reduces.refl _).flip,b⟩

/-- Exactly the degrees which are 2-REA relative to the second jump
occur on its upper cone. Enumerability concerns a representative
of the degree and need not hold for an arbitrary equivalent set. -/
theorem upperCone {S : Oracle.Pred} (d : Oracle.Adaptive Oracle.second S) :
    (∃ x : T → Bool, Index.Computable (fun n => Index.code (x (Index.read n))) ∧
      Oracle.Adaptive S (agreementAt x) ∧ Oracle.Adaptive (agreementAt x) S) ↔
    ∃ F G, Oracle.Adaptive S F ∧ Oracle.Adaptive F S ∧
      Oracle.Adaptive Oracle.second G ∧ Oracle.CE Oracle.second G ∧
      Oracle.Adaptive G F ∧ Oracle.CE G F := by
  simp only [Oracle.adaptive_iff] at d ⊢
  constructor
  · rintro ⟨x,h,a,b⟩
    have c := d.trans a
    have eq := (Oracle.Reduces.refl (Oracle.neg (agreementAt x))).flip
    rw [Divergent.doubleNeg] at eq
    obtain ⟨G,u,v,k,l⟩ := (UniqueRows.twoStepsIff (c.trans eq)).mp (projectionBound h)
    exact ⟨_,G,a.trans eq,b.flip,u,v,k,l⟩
  · rintro ⟨F,G,a,b,u,v,k,l⟩
    obtain ⟨x,p,m,t⟩ := Series.realize (F := F) ⟨G,u,v,k,l⟩
    refine ⟨x,((p.comp Index.P.self.decode).encode.num.computable),?_⟩
    rw [(agreement_eq x).1]
    exact ⟨a.trans ((Oracle.ofManyOne m).trans (Oracle.Reduces.refl _).flip),t.trans b⟩

/-- The components of the difference need not be computable in F.
The reduction to disagreement is many-one. -/
theorem realizeDifference {F : Oracle.Pred} (a : Oracle.Adaptive (Oracle.jump Oracle.zero) F)
    (d : Divergent.Difference Oracle.second F) :
    ∃ x : T → Bool, Index.P x ∧ Index.ManyOne F (Oracle.neg (agreementAt x)) ∧
      Oracle.Adaptive F (agreementAt x) ∧ Oracle.Adaptive (agreementAt x) F := by
  simp only [Oracle.adaptive_iff] at a ⊢
  obtain ⟨x,p,m,b⟩ := Tagged.realize a d
  refine ⟨x,p,?_⟩
  rw [(agreement_eq x).1]
  exact ⟨m,(Oracle.ofManyOne m).trans (Oracle.Reduces.refl _).flip,b⟩

/-- Membership of a Turing degree in the spectrum. -/
def Occurs (S : Oracle.Pred) :=
  ∃ x : T → Bool, Index.Computable (fun n => Index.code (x (Index.read n))) ∧
    Oracle.Adaptive S (agreementAt x) ∧ Oracle.Adaptive (agreementAt x) S

theorem differenceDegree {S F : Oracle.Pred}
    (a : Oracle.Adaptive (Oracle.jump Oracle.zero) S)
    (b : Oracle.Adaptive S F) (c : Oracle.Adaptive F S)
    (d : Divergent.Difference Oracle.second F) : Occurs S := by
  simp only [Occurs,Oracle.adaptive_iff] at a b c ⊢
  obtain ⟨x,p,m,t⟩ := Tagged.realize (a.trans b) d
  refine ⟨x,(p.comp Index.P.self.decode).encode.num.computable,?_⟩
  rw [(agreement_eq x).1]
  exact ⟨b.trans ((Oracle.ofManyOne m).trans (Oracle.Reduces.refl _).flip),t.trans c⟩

/-- Below the second jump, occurrence is equivalent to computing the first jump. -/
theorem lowerCone {S : Oracle.Pred} (d : Oracle.Adaptive S Oracle.second) :
    Occurs S ↔ Oracle.Adaptive (Oracle.jump Oracle.zero) S := by
  constructor
  · rintro ⟨x,_,_,g⟩
    exact Oracle.adaptive_iff.mpr ((Oracle.adaptive_iff.mp
      (universalFirst (fun p => x p = true))).trans (Oracle.adaptive_iff.mp g))
  · intro a
    have r := Oracle.adaptive_iff.mpr (Oracle.Reduces.refl S)
    exact differenceDegree a r r (Tagged.easy (Oracle.adaptive_iff.mp d).1)

/-- Any occurring degree outside the lower cone bounds an occurring
degree outside that cone represented by a difference. -/
theorem escapingSubdegree {S : Oracle.Pred} (h : Occurs S)
    (d : ¬ Oracle.Adaptive S Oracle.second) :
    ∃ U, Divergent.Difference Oracle.second U ∧ Occurs U ∧
      Oracle.Adaptive (Oracle.jump Oracle.zero) U ∧ Oracle.Adaptive U S ∧
      ¬ Oracle.Adaptive U Oracle.second := by
  obtain ⟨x,e,f,g⟩ := h
  simp only [Oracle.adaptive_iff] at d f g ⊢
  have flip := (Oracle.Reduces.refl (Oracle.neg (agreementAt x))).flip
  rw [Divergent.doubleNeg] at flip
  obtain ⟨U,b,k,v,z⟩ := Tagged.subdegree (projectionBound e)
    (fun r => d (f.trans (flip.trans r)))
  have l := Oracle.adaptive_iff.mpr (Oracle.Reduces.refl U)
  exact ⟨U,k,differenceDegree (Oracle.adaptive_iff.mpr b) l l k,b,v.trans g.flip,z⟩

/-- Minimal among degrees above the first jump escaping the lower cone.
Equivalence with the representative U is by the two displayed reductions. -/
theorem minimalOutside {S : Oracle.Pred} (a : Oracle.Adaptive (Oracle.jump Oracle.zero) S)
    (d : ¬ Oracle.Adaptive S Oracle.second)
    (m : ∀ U, Oracle.Adaptive (Oracle.jump Oracle.zero) U → Oracle.Adaptive U S →
      ¬ Oracle.Adaptive U Oracle.second → Oracle.Adaptive S U) :
    Occurs S ↔ ∃ U, Divergent.Difference Oracle.second U ∧
      Oracle.Adaptive S U ∧ Oracle.Adaptive U S := by
  constructor
  · intro h
    obtain ⟨U,k,_,b,z,y⟩ := escapingSubdegree h d
    exact ⟨_,k,m U b z y,z⟩
  · rintro ⟨U,k,b,c⟩
    exact differenceDegree a b c k

/-- Disagreement is a projection of a difference over the second jump
which it can decide. No assumption that disagreement computes that jump. -/
theorem pureProjectionBound {x : T → Bool}
    (h : Index.Computable (fun n => Index.code (x (Index.read n)))) :
    Oracle.Adaptive (Oracle.jump Oracle.zero) (Oracle.neg (agreementAt x)) ∧
      ∃ U, Divergent.Difference Oracle.second U ∧
        Oracle.Adaptive U (Oracle.neg (agreementAt x)) ∧
        ∀ i, ¬ agreementAt x i ↔ ∃ j, U (Index.pair i j) := by
  rw [(agreement_eq x).1]
  simp only [Oracle.adaptive_iff]
  exact Mixed.projects (Spectrum.decidableCE h)

/-- The numerical condition uses no term syntax. One representative
F of the degree is the domain of a difference U which it can decide.
Enumeration of the two parts is relative to the second jump. -/
def ProjectionDegree (S : Oracle.Pred) :=
  ∃ F, Oracle.Adaptive S F ∧ Oracle.Adaptive F S ∧
    Oracle.Adaptive (Oracle.jump Oracle.zero) F ∧
    ∃ U, Divergent.Difference Oracle.second U ∧ Oracle.Adaptive U F ∧
      ∀ i, F i ↔ ∃ j, U (Index.pair i j)

/-- The realizing parameter is primitive recursive. Positive instances
of the specified representative map to disagreement on closed pairs. -/
theorem realizeProjection {F : Oracle.Pred}
    (a : Oracle.Adaptive (Oracle.jump Oracle.zero) F)
    (h : ∃ U, Divergent.Difference Oracle.second U ∧ Oracle.Adaptive U F ∧
      ∀ i, F i ↔ ∃ j, U (Index.pair i j)) :
    ∃ x : T → Bool, Index.P x ∧ Index.ManyOne F (Oracle.neg (agreementAt x)) ∧
      Oracle.Adaptive F (agreementAt x) ∧ Oracle.Adaptive (agreementAt x) F ∧
      Hits.ClosedMap F (agreementAt x) := by
  simp only [Oracle.adaptive_iff] at a h ⊢
  obtain ⟨x,p,m,b,g⟩ := Hits.realize (F := F) ⟨a,h⟩
  refine ⟨x,p,?_⟩
  rw [(agreement_eq x).1]
  exact ⟨m,(Oracle.ofManyOne m).trans (Oracle.Reduces.refl _).flip,b,g⟩

/-- Exact Turing degree spectrum for computably decidable parameters,
on all finite open pairs in the original named contexts. -/
theorem degreeSpectrum (S : Oracle.Pred) : Occurs S ↔ ProjectionDegree S := by
  constructor
  · rintro ⟨x,d,b,c⟩
    refine ⟨Oracle.neg (agreementAt x),?_,?_,pureProjectionBound d⟩
    · have t := (Oracle.Reduces.refl (Oracle.neg (agreementAt x))).flip
      rw [Divergent.doubleNeg] at t
      exact Oracle.adaptive_iff.mpr ((Oracle.adaptive_iff.mp b).trans t)
    · exact Oracle.adaptive_iff.mpr (Oracle.adaptive_iff.mp c).flip
  · rintro ⟨F,b,c,a,h⟩
    obtain ⟨x,p,_,u,v,_⟩ := realizeProjection a h
    refine ⟨x,(p.comp Index.P.self.decode).encode.num.computable,?_,?_⟩
    · exact Oracle.adaptive_iff.mpr ((Oracle.adaptive_iff.mp b).trans (Oracle.adaptive_iff.mp u))
    · exact Oracle.adaptive_iff.mpr ((Oracle.adaptive_iff.mp v).trans (Oracle.adaptive_iff.mp c))

/-- The same spectrum is attained with primitive recursive parameters. -/
theorem primitiveSpectrum (S : Oracle.Pred) :
    (∃ x : T → Bool, Index.P x ∧
      Oracle.Adaptive S (agreementAt x) ∧ Oracle.Adaptive (agreementAt x) S) ↔
        ProjectionDegree S := by
  constructor
  · rintro ⟨x,p,b,c⟩
    exact (degreeSpectrum S).mp ⟨x,(p.comp Index.P.self.decode).encode.num.computable,b,c⟩
  · rintro ⟨F,b,c,a,h⟩
    obtain ⟨x,p,_,u,v,_⟩ := realizeProjection a h
    exact ⟨x,p,Oracle.adaptive_iff.mpr ((Oracle.adaptive_iff.mp b).trans (Oracle.adaptive_iff.mp u)),
      Oracle.adaptive_iff.mpr ((Oracle.adaptive_iff.mp v).trans (Oracle.adaptive_iff.mp c))⟩

/-- Allowing enumerable parameters changes no degree. -/
theorem enumerableSpectrum (S : Oracle.Pred) :
    (∃ X : T → Prop, Ber.Enumerable X ∧
      Oracle.Adaptive S (Ber.AtPair (agrees (Active X))) ∧
      Oracle.Adaptive (Ber.AtPair (agrees (Active X))) S) ↔ ProjectionDegree S := by
  have eq (X) : agrees (Active X) = NamedEquiv (SA X) :=
    funext fun _ => funext fun _ => propext (compare _ _ _)
  constructor
  · rintro ⟨X,d,b,c⟩
    rw [eq] at b c
    simp only [ProjectionDegree,Oracle.adaptive_iff]
    have t := (Oracle.Reduces.refl (Oracle.neg (Spectrum.decision X))).flip
    rw [Divergent.doubleNeg] at t
    exact ⟨_,(Oracle.adaptive_iff.mp b).trans t,(Oracle.adaptive_iff.mp c).flip,
      Mixed.projects d⟩
  · intro h
    obtain ⟨x,d,b,c⟩ := (degreeSpectrum S).mpr h
    exact ⟨_,Spectrum.decidableCE d,b,c⟩

end TLCA18
