import HitVisible

/-! Finitely many row queries suffice on any raw path.
The row test is allowed to search through unboundedly many positions. -/
namespace TLCA18.Hits
open Interaction T Index Degree Oracle Ribbon
open Divergent (leftInput rightInput)
open Series (pathTest size sizeP allow unrestrictedP startCode startP)

def hit (s : Store) (V : Pred) (x : Nat) :=
  ∃ k, positions s (pair x k) ∧ V (pair (L x) k)

variable {s : Store} {F V : Pred}

theorem decideAlong {E D : Pred} {valid : Nat × Nat → Bool}
    (v : P valid) (base : Reduces (jump zero) F) (q : Reduces D F)
    (get : ∀ n, E n → ∃ t, valid (n,t) = true)
    (test : ∀ n t, valid (n,t) = true →
      (¬ E n ↔ ∃ i, i < size (n,t) ∧ D (pair i n))) : Reduces E F := by
  have anyPath : CE zero (fun n => ∃ t, valid (n,t) = true) :=
    ce_iff.mpr (project (q := fun n t => valid (n,t) = true) (basic v))
  let f := fun z : (Nat × Nat) × Nat => pair z.2 z.1.1
  have addr : P f := P.self.snd.pairing P.self.fst.fst
  have misses : Semi F (fun z : Nat × Nat => ∀ i, i < size z → ¬ D (pair i z.1)) :=
    bounded (q := fun z i => ¬ D (pair i z.1)) sizeP ((ce_iff.mp q.2).comp addr)
  have lt : Semi F (fun z : (Nat × Nat) × Nat => z.2 < size z.1) :=
    (basic (P.self.snd.mem (sizeP.comp P.self.fst).range)).congr (fun z => by simp)
  have hits : Semi F (fun z : Nat × Nat => ∃ i, i < size z ∧ D (pair i z.1)) :=
    project (q := fun z i => i < size z ∧ D (pair i z.1))
      (lt.and ((ce_iff.mp q.1).comp addr))
  constructor
  · apply ce_iff.mpr
    apply (project (q := fun n t => valid (n,t) = true ∧
      ∀ i, i < size (n,t) → ¬ D (pair i n)) ((basic v).and misses)).congr
    intro n
    constructor
    · rintro ⟨t,a,b⟩
      exact Classical.byContradiction fun neg =>
        let ⟨i,j,x⟩ := (test _ _ a).mp neg
        b i j x
    · intro h
      obtain ⟨t,a⟩ := get n h
      exact ⟨t,a,fun i j x => (test _ _ a).mpr ⟨i,j,x⟩ h⟩
  · apply ce_iff.mpr
    apply ((ce_iff.mp (anyPath.leJump.trans base).2).or (project
      (q := fun n t => valid (n,t) = true ∧
        ∃ i, i < size (n,t) ∧ D (pair i n)) ((basic v).and hits))).congr
    intro n
    constructor
    · rintro (a|⟨t,a,b⟩) h
      · exact a (get n h)
      · exact (test _ _ a).mpr b h
    · intro h
      by_cases d : ∃ t, valid (n,t) = true
      · obtain ⟨t,a⟩ := d
        exact .inr ⟨t,a,(test _ _ a).mp h⟩
      · exact .inl d

theorem upper (r : Reads s V) (b : Reduces (jump zero) F) (q : Reduces (hit s V) F) :
    Reduces (Ber.AtPair (EqX (system s))) F := by
  have a : P (pathTest (system s) allow) := (unrestrictedP (system s)).comp
    (P.self.fst.leftN.decode.mk (P.self.fst.rightN.decode.mk P.self.snd.decode))
  apply decideAlong a b q
  · intro n h
    obtain ⟨l,d⟩ := forced h
    exact ⟨code l,by simpa [pathTest] using d⟩
  · intro n t h
    simp only [Ber.AtPair,hit,positions,left,right,rightInput,leftInput]
    exact characterization r h

theorem cellAnswer (s : Store) (i : Nat) :
    Answer s (cell s i) ↔ Answer s (s.body i) :=
  (ofExposed (s := s) (i := i) (.base .refl)).answer

theorem row (r : Reads s V) (d : ∀ i, F i ↔ ∃ k, V (pair i k)) (i : Nat) :
    EqX (system s) (s.tape 0 i 0) (s.tape 1 i 0) ↔ ¬ F i := by
  constructor
  · intro h a
    obtain ⟨k,x⟩ := (d i).mp a
    have m := (named_equiv (.active (Allowed s))).mp h
    have e := (run s 0 i).read (O := Answer s) (fun z => betaX z.red)
      (fun _ => cellClosed _ _) (run s 1 i) (fun _ => cellClosed _ _) m k
    rw [cellAnswer,cellAnswer] at e
    exact (r _ _ (by simp)).mpr ⟨by simp [Tagged.opposite],by simpa⟩ e
  · intro a
    apply (named_equiv (.active (Allowed s))).mpr
    intro C
    have w : Series.Mirror (matching s i) (s.tape 0 i 0) (s.tape 1 i 0) :=
      .tape 0 .refl .refl
    apply Classical.byContradiction
    intro diff
    obtain ⟨u,v,g,z,x,y⟩ := pivot (aligned _ _) (w.fill C id) diff
    have t := (r u v g).mp fun b =>
      diff ((ofExposed x).answer.trans (b.trans (ofExposed y).answer.symm))
    apply a
    apply (d i).mpr
    exact ⟨R (R u),by rw [← z,join]; exact t.2⟩

theorem lower (r : Reads s V) (d : ∀ i, F i ↔ ∃ k, V (pair i k)) :
    ManyOne F (neg (Ber.AtPair (EqX (system s)))) := by
  refine ⟨startCode (system s),(startP _).num.computable,fun i => ?_⟩
  simp only [neg,Ber.AtPair,startCode,left,right,Index.recover,system]
  exact (Classical.not_not.symm.trans (not_congr (row r d i).symm))

theorem transfer (s : Store) : Problem (decideX (system s)) = Ber.AtPair (EqX (system s)) := by
  have e : (fun p => decideX (system s) p = true) = parameter (system s) :=
    funext fun p => propext (decideX_spec _ _)
  unfold Problem Spectrum.relation
  rw [e]

end TLCA18.Hits
