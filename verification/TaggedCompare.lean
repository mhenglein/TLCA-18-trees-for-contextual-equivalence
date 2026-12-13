import TaggedEvidence

/-! Find one finite path, then decide whether the two endpoint
certificates can be produced on opposite sides of an enabled group. -/
namespace TLCA18.Tagged
open Interaction T Index Degree Oracle

theorem firstPath {B S E Q : Pred} (base : Reduces (jump zero) B) (data : Reduces S B)
    {valid : Nat × Nat → Bool} (v : P valid)
    {bound : Nat × Nat → Nat} (l : P bound)
    {addr : (Nat × Nat) × List Nat → Nat} (f : P addr) (q : Reduces Q B)
    (get : ∀ n, E n → ∃ t, valid (n,t) = true)
    (test : ∀ n t, valid (n,t) = true →
      (E n ↔ Q (addr ((n,t),prefixOf S (bound (n,t)))))) :
    Reduces E B := by
  let claim := fun z : Nat × Nat => Q (addr (z,prefixOf S (bound z)))
  have yes : Semi B claim := finiteRead data q l f
  have no : Semi B (fun z => ¬ claim z) := finiteRead data q.flip l f
  have anyPath : CE zero (fun n => ∃ t, valid (n,t) = true) := ce_iff.mpr
    (project (q := fun n t => valid (n,t) = true) (basic v))
  have absent := anyPath.leJump.trans base
  constructor
  · apply ce_iff.mpr
    apply (project (q := fun n t => valid (n,t) = true ∧ claim (n,t))
      ((basic v).and yes)).congr
    intro n
    constructor
    · rintro ⟨t,a,b⟩; exact (test n t a).mpr b
    · intro h
      obtain ⟨t,a⟩ := get n h
      exact ⟨t,a,(test n t a).mp h⟩
  · apply ce_iff.mpr
    apply ((ce_iff.mp absent.2).or (project
      (q := fun n t => valid (n,t) = true ∧ ¬ claim (n,t)) ((basic v).and no))).congr
    intro n
    constructor
    · rintro (u|⟨t,a,b⟩) d
      · exact u (get n d)
      · exact b ((test n t a).mp d)
    · intro d
      by_cases x : ∃ t, valid (n,t) = true
      · obtain ⟨t,a⟩ := x
        exact .inr ⟨t,a,fun e => d ((test n t a).mpr e)⟩
      · exact .inl x


variable {s : Store} {F : Pred}

theorem upper (h : Reads s F) (base : Reduces (jump zero) F) :
    Reduces (Ber.AtPair (EqX s.m)) F := by
  let v := fun p : Nat × Nat => cert s.m (read (L p.1)) (read (R p.1)) (read p.2)
  have a : P v := (certP s.m).comp (P.self.fst.leftN.decode.mk
    (P.self.fst.rightN.decode.mk P.self.snd.decode))
  let addr := fun z : (Nat × Nat) × List Nat =>
    code ((read (L z.1.1) : T), (read (R z.1.1) : T), z.2)
  have ask : P addr :=
    (P.self.fst.fst.leftN.decode.mk (P.self.fst.fst.rightN.decode.mk P.self.snd)).encode
  apply firstPath base (Reduces.refl F) a (PathOracle.boundP.comp P.self.snd.decode)
    ask (((queryCE s).leJump.trans base).flip)
  · intro n e
    obtain ⟨l,d⟩ := forced e
    exact ⟨code l,by simpa [v] using d⟩
  · intro n t u
    simp only [neg,query,addr,Index.recover,Ber.AtPair]
    exact (Classical.not_not.symm.trans (not_congr (characterization h u)))

theorem cellAnswer (s : Store) (i : Nat) :
    AnswerX s.m (s.m.term i) ↔ AnswerX s.m (s.body i) :=
  (ofExposed (s := s) (i := i) (.base .refl)).answer

theorem cells {i j} (g : R i = R j) (s : Store) :
    EqX s.m (s.m.term i) (s.m.term j) ↔
      (AnswerX s.m (s.body i) ↔ AnswerX s.m (s.body j)) := by
  rw [← cellAnswer,← cellAnswer]
  apply (named_equiv (.active (parameter s.m))).trans
  constructor
  · intro h
    have r := h .hole
    simp only [Context.fill,ren_id] at r
    exact r
  · intro a C
    have l : Link s.m i j (s.m.term i) (s.m.term j) := .mark .refl .refl
    exact Classical.byContradiction fun d => ((difference g (l.fill C id)).mp d).2.2 a

theorem lower (h : Reads s F) :
    ManyOne F (neg (Ber.AtPair (EqX s.m))) := by
  have term (i : Nat) := (s.m.eff.comp ((P.const i).pairing P.self)).encode.num
  refine ⟨_,((term 0).mk (term 1)).computable,fun n => ?_⟩
  change F n ↔ ¬ Ber.AtPair (EqX s.m) (pair (code (s.m.term (pair 0 n))) (code (s.m.term (pair 1 n))))
  have e : R (pair 0 n) = R (pair 1 n) := by simp
  simp only [Ber.AtPair,left,right,Index.recover,cells e,h _ _ e]
  simp [opposite]

theorem transfer (m : Bank) : Problem (decideX m) = Ber.AtPair (EqX m) := by
  have e : (fun t => decideX m t = true) = parameter m :=
    funext fun t => propext (decideX_spec m t)
  unfold Problem Spectrum.relation
  rw [e]

end TLCA18.Tagged
