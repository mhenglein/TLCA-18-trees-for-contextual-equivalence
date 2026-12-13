import MixedWeak

/-! The mixed branch is enumerable in the second jump. Deciding the
joint restriction only needs disagreement and the first jump. -/
namespace TLCA18.Mixed
open Interaction T Index Oracle Ber Divergent

variable {X : T → Prop} {p q : Nat → T}

theorem rev (p : T) (l : List T) : rebuild p l = spine p l.reverse := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.reverse_cons,spine_append,← ih]
    rfl

theorem trialsCost (d : Enumerable X) (a : P p) :
    Semi second (fun n => ¬ Inert X (p n)) := by
  apply (someCode (r := fun n w => ∃ l, SA X (rebuild ((p n).sub (subst w)) l))
    (someCode (r := fun z : Nat × List Nat => fun l =>
      SA X (rebuild ((p z.1).sub (subst z.2)) l))
      (activityCost d (rebuildP.comp
        ((substP.comp (P.self.fst.snd.mk (a.comp P.self.fst.fst))).mk P.self.snd))))).congr
  intro n
  constructor
  · rintro ⟨w,l,h⟩ z
    rw [rev] at h
    exact z _ _ h
  · intro h
    unfold Inert FailsAll at h
    obtain ⟨s,v⟩ := Classical.not_forall.mp h
    obtain ⟨l,t⟩ := Classical.not_forall.mp v
    obtain ⟨w,e⟩ := finiteSub s [p n]
    exact ⟨w,l.reverse,by rw [e _ (.head _),rev,List.reverse_reverse]; exact Classical.byContradiction t⟩

theorem signalCost (d : Enumerable X) (a : P p) (b : P q) :
    Semi second (fun n => Signal X (p n) (q n)) :=
  (liftSemi (refuse (weakCost a))).and ((liftSemi (liftSemi (weakCost b))).and
    ((liftSemi (failCost d a b)).or ((trialsCost d a).or (trialsCost d b))))

theorem witnessCost (d : Enumerable X) (a : P p) (b : P q) :
    Difference second (fun n => Witness X (p n) (q n)) :=
  ⟨_,_,ce_iff.mpr ((enterCost d a b).or ((signalCost d a b).or (signalCost d b a))),
    ce_iff.mpr ((liftSemi (refuse (weakCost a))).and
      ((liftSemi (refuse (weakCost b))).and (leaveCost d a b))),fun _ => witnessIff d⟩

theorem witnessDecision (a : P p) (b : P q) (X : T → Prop) :
    Reduces (fun n => Witness X (p n) (q n)) (neg (Spectrum.decision X)) := by
  let F := neg (Spectrum.decision X)
  have k : Reduces first F := (Spectrum.firstBound X).trans (by
    have h := (Reduces.refl F).flip
    unfold F at h
    rw [doubleNeg] at h
    exact h)
  have g : Reduces (fun n => ¬ NamedEquiv (SA X) (p n) (q n)) F :=
    (Reduces.refl F).pre (a.encode.pairing b.encode) (by
      simp [F,neg,Spectrum.decision,AtPair])
  constructor
  · exact ce_iff.mpr ((((refuse (weakCost a)).change k).or
      ((refuse (weakCost b)).change k)).and (ce_iff.mp g.1))
  · apply ce_iff.mpr
    apply ((((liftSemi (weakCost a)).change k).and
      ((liftSemi (weakCost b)).change k)).or (ce_iff.mp g.2)).congr
    intro n
    unfold neg Witness
    grind

end TLCA18.Mixed
