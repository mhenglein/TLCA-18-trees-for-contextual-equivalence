import PairedFrame

/-! Read the finite set of relevant group permissions, then ask one
ordinary halting question for each direction. -/
namespace TLCA18.Paired
open Interaction T Index Spectrum Oracle Finite

def frozen (n i _ : Nat) := decide (lookup (read n) i = 1)

theorem frozenPR : rowPR frozen :=
  (lookupP P.self.fst.decode P.self.snd.fst).test (P.const 1)

theorem prefixMatch (A : Pred) (p q : T) :
    ToTarget (permits frozen (code (prefixOf A (nodes p)))) p q ↔ ToTarget A p q := by
  have e (i) (b : i < nodes p) :
      permits frozen (code (prefixOf A (nodes p))) i ↔ A i := by
    simp [permits,frozen,lookup_prefix b,codeBit]
  constructor
  · rintro ⟨_,d,h⟩
    exact ⟨_,d,h.support fun i b => (e i b).mp⟩
  · rintro ⟨_,d,h⟩
    exact ⟨_,d,h.support fun i b => (e i b).mpr⟩

def queryAt (z : Nat) :=
  ToTarget (permits frozen (R z)) (read (L (L z))) (read (R (L z)))

theorem queryCE : CE zero queryAt := by
  apply ce_iff.mpr
  apply (project (q := fun z s => probe frozen (R z) (read (L (L z))) (read (R (L z))) s = true)
    (basic ((probeP frozenPR).comp
      (P.self.fst.rightN.mk (P.self.fst.leftN.leftN.decode.mk
        (P.self.fst.leftN.rightN.decode.mk P.self.snd)))))).congr
  exact fun _ => probe_iff.symm

def directed (A : Pred) (n : Nat) := ToTarget A (read (L n)) (read (R n))

theorem oneDirection {A B : Pred} (a : Reduces A B) (b : Reduces (jump zero) B) :
    Reduces (directed A) B := by
  have u : P (fun z : Nat × List Nat => pair z.1 (code z.2)) :=
    P.self.fst.pairing P.self.snd.encode
  have v : P (fun n : Nat => nodes (read (L n))) := P.self.leftN.decode.nodes
  have d := queryCE.leJump.trans b
  have e (n : Nat) :
      queryAt (pair n (code (prefixOf A (nodes (read (L n)))))) ↔ directed A n := by
    simp only [queryAt,directed,left,right,prefixMatch]
  exact ⟨ce_iff.mpr ((finiteRead a d v u).congr e),
    ce_iff.mpr ((finiteRead a d.flip v u).congr (fun n => not_congr (e n)))⟩

theorem bothDirections {f : Grid} {B : Pred} (a : Reduces (allRows f) B)
    (b : Reduces (jump zero) B) : Reduces (Degree.Problem (check f)) B := by
  have u := oneDirection a b
  have v : Reduces (fun n => ToTarget (allRows f) (read (R n)) (read (L n))) B :=
    u.pre (P.self.rightN.pairing P.self.leftN) (by simp [directed])
  constructor
  · apply ce_iff.mpr
    exact ((ce_iff.mp u.1).and (ce_iff.mp v.1)).congr fun _ => (characterized f _ _).symm
  · apply ce_iff.mpr
    apply ((ce_iff.mp u.2).or (ce_iff.mp v.2)).congr
    intro n
    simp only [neg,directed,Degree.Problem,Ber.AtPair,characterized]
    constructor
    · rintro (a|b) h
      · exact a h.1
      · exact b h.2
    · intro h
      by_cases t : ToTarget (allRows f) (read (L n)) (read (R n))
      · exact .inr fun k => h ⟨t,k⟩
      · exact .inl t

theorem swapTest {f : Grid} (e : Nat) :
    relation (check f) (key (pair e 0)) (key (pair e 1)) ↔ allRows f e := by
  rw [characterized]
  constructor
  · rintro ⟨⟨_,d,h⟩,_⟩
    rw [keyFixed d] at h
    rcases h.key_inv with a|⟨_,_,_,c⟩
    · have y := congrArg Labels.index (T.app.inj a).2
      have z := congrArg R (show pair e 1 = pair e 0 by simpa only [Labels.readIndex] using y)
      simp at z
    · rwa [left] at c
  · intro a
    have h : Match (allRows f) (key (pair e 0)) (key (pair e 1)) :=
      .swap (by simp) (by simpa)
    exact ⟨⟨_,.refl,h⟩,⟨_,.refl,h.symm⟩⟩

theorem encodeRows (f : Grid) : ManyOne (allRows f) (Degree.Problem (check f)) := by
  have k (j : Nat) : P (fun i => key (pair i j)) :=
    (P.const loop).app (P.self.pairing (P.const j)).numeral
  refine ⟨_,((k 0).encode.num.mk (k 1).encode.num).computable,fun n => ?_⟩
  change allRows f n ↔ Ber.AtPair (relation (check f))
    (pair (code (key (pair n 0))) (code (key (pair n 1))))
  simp only [Ber.AtPair,left,right,Index.recover,swapTest]

theorem realize {S : Pred} (h : Pi₂ S) (d : Reduces (jump zero) S) :
    ∃ x : T → Bool, P x ∧ ManyOne S (Degree.Problem x) ∧ Reduces (Degree.Problem x) S := by
  obtain ⟨f,a,e⟩ := normal₂.mp h
  have w : S = allRows f := funext fun n => propext (e n)
  subst S
  exact ⟨check f,checkP a,encodeRows f,bothDirections (Reduces.refl _) d⟩

theorem belowSecond {S : Pred} (h : CE (jump zero) S) (d : Reduces (jump zero) S) :
    ∃ x : T → Bool, P x ∧ Reduces S (Degree.Problem x) ∧ Reduces (Degree.Problem x) S := by
  obtain ⟨V,g,e⟩ := lower h (jumpCE zero)
  obtain ⟨f,a,b⟩ := ground g
  have z : Pi₂ (neg S) := by
    refine normal₂.mpr ⟨fun n i j => f (pair n i,j),?_,fun n => ?_⟩
    · exact a.comp ((P.self.fst.pairing P.self.snd.fst).mk P.self.snd.snd)
    · simp [neg,e,b,Complexity.Total]
  have r := (Reduces.refl S).flip
  have u : Reduces S (neg S) := by
    have y := (Reduces.refl (neg S)).flip
    rwa [show neg (neg S) = S by funext i; simp [neg]] at y
  obtain ⟨x,y,p,q⟩ := realize z (d.trans u)
  exact ⟨x,y,u.trans (ofManyOne p),q.trans r⟩

def Inside (S : Pred) := Strict (jump zero) S ∧ Strict S second

theorem inside {S : Pred} (h : CE (jump zero) S) (a : Inside S) :
    ∃ x, P x ∧ Inside (Degree.Problem x) ∧
      Reduces S (Degree.Problem x) ∧ Reduces (Degree.Problem x) S := by
  obtain ⟨⟨d,n⟩,v,w⟩ := a
  obtain ⟨x,r,t,z⟩ := belowSecond h d
  exact ⟨x,r,⟨⟨d.trans t,fun q => n (t.trans q)⟩,z.trans v,fun q => w (q.trans z)⟩,t,z⟩

theorem incomparable :
    ∃ x y, P x ∧ P y ∧ Inside (Degree.Problem x) ∧ Inside (Degree.Problem y) ∧
      ¬ Reduces (Degree.Problem x) (Degree.Problem y) ∧
      ¬ Reduces (Degree.Problem y) (Degree.Problem x) := by
  obtain ⟨A,D,a,d,f,g⟩ := History.injury (jump zero)
  obtain ⟨u,s⟩ := between a d f g
  obtain ⟨v,t⟩ := between d a g f
  obtain ⟨x,p,j,b,c⟩ := inside u s
  obtain ⟨y,q,k,e,r⟩ := inside v t
  refine ⟨x,y,p,q,j,k,fun z => ?_,fun z => ?_⟩
  · obtain ⟨i,w⟩ := index (((rightJoin _ _).trans b).trans (z.trans r)).2
    exact f i w
  · obtain ⟨i,w⟩ := index (((rightJoin _ _).trans e).trans (z.trans c)).2
    exact g i w

end TLCA18.Paired
