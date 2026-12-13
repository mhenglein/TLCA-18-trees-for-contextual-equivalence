import TuringParity

/-! A Π₂ test for the endpoints of a fixed certificate, supplied the
correct oracle prefix. Invalid certificates do not imply agreement. -/
namespace TLCA18.PathOracle
open Interaction T Index Degree Oracle

def test (m : Bank) (x i j : Nat) :=
  decide (count m (read (L x)) (read (R x)) (L i) (max (R i) j) = 0)

def question (m : Bank) (x : Nat) := Complexity.Total (test m x)

theorem questionTwo (m : Bank) : Pi₂ (question m) := by
  refine normal₂.mpr ⟨test m,?_,fun _ => Iff.rfl⟩
  exact ((countP m).comp (P.self.fst.leftN.decode.mk (P.self.fst.rightN.decode.mk
    (P.self.snd.fst.leftN.mk (P.self.snd.fst.rightN.maxN P.self.snd.snd))))).test (P.const 0)

theorem test_iff {m : Bank} {p q : T} {l : Path} (h : check m p q l = true) :
    MarkAgree m p q ↔ question m (code (l,prefixOf (bits m) (bound l))) := by
  have u : MarkAgree m p q ↔ ∀ c, equalAt m p q c :=
    (named_equiv (.active (markSet m))).trans Ber.encodedContexts
  rw [u]
  simp only [question,Complexity.Total,test,codePair,left,right,Index.recover,
    decide_eq_true_eq]
  have z (c) := limit h (Nat.le_refl _) c
  constructor
  · intro v i
    obtain ⟨t,y⟩ := z (L i)
    refine ⟨t,?_⟩
    rw [y _ (Nat.le_max_right _ _),(bit_false _).mpr (fun d => d (v _))]
    rfl
  · intro a c
    obtain ⟨t,y⟩ := z c
    obtain ⟨s,b⟩ := a (pair c t)
    rw [left,right,y _ (Nat.le_max_left _ _)] at b
    exact Classical.byContradiction ((bit_false _).mp ((codeNot _).mp b))

theorem upper {B : Pred} (m : Bank) (base : Reduces second B)
    (data : Reduces (bits m) B) : Reduces (Ber.AtPair (MarkAgree m)) B := by
  let v := fun p : Nat × Nat => check m (read (L p.1)) (read (R p.1)) (read p.2)
  have a : P v := (checkP m).comp (P.self.fst.leftN.decode.mk
    (P.self.fst.rightN.decode.mk P.self.snd.decode))
  have ask : P (fun z : (Nat × Nat) × List Nat => code ((read z.1.2 : Path),z.2)) :=
    (P.self.fst.snd.decode.mk P.self.snd).encode
  apply viaPath base data a (boundP.comp P.self.snd.decode) ask (questionTwo m)
  · intro n h
    obtain ⟨l,d⟩ := markConnected h
    exact ⟨code l,by simpa [v] using d⟩
  · intro n t h
    exact test_iff h

theorem transferred (m : Bank) : Problem (allowed m) = Ber.AtPair (MarkAgree m) := by
  have e : (fun t => allowed m t = true) = markSet m :=
    funext fun t => propext (hits m t)
  unfold Problem Spectrum.relation
  rw [e]

/-- This hypothesis is needed only at the zeroth entry of the sequence. -/
theorem readBits {m : Bank} {S : Pred} (first : bits m 0)
    (rest : ∀ i, bits m (i+1) ↔ S i) : Reduces (bits m) S := by
  have on := P.self.test (P.const (0 : Nat))
  have shift : P (fun i : Nat => i-1) := P.self.minus (P.const 1)
  have yes := (ce_iff.mp (Reduces.refl S).1).comp shift
  have no := (ce_iff.mp (Reduces.refl S).2).comp shift
  constructor
  · apply ce_iff.mpr
    apply ((basic on).or yes).congr
    rintro (_|n) <;> simp [first,rest]
  · apply ce_iff.mpr
    apply ((basic on.neg).and no).congr
    rintro (_|n) <;> simp [first,rest,neg]

theorem lower {m : Bank} {S : Pred} (first : bits m 0)
    (rest : ∀ i, bits m (i+1) ↔ S i) : ManyOne S (Ber.AtPair (MarkAgree m)) := by
  have g := (m.eff.comp (P.self.plus (P.const 1))).encode.num
  refine ⟨_,(g.mk (PR.const (code (m.term 0)))).computable,fun n => ?_⟩
  change S n ↔ Ber.AtPair (MarkAgree m) (pair (code (m.term (n+1))) (code (m.term 0)))
  simp only [Ber.AtPair,left,right,Index.recover,markBankEq]
  exact (rest n).symm.trans ⟨fun h => ⟨fun _ => first,fun _ => h⟩,fun h => h.mpr first⟩

end TLCA18.PathOracle
