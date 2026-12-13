import MixedInert
import MixedNeutral

/-! A divergent term and a weak term agree exactly when both are
inactive on all trials and their passive probes agree. -/
namespace TLCA18.Mixed
open Interaction T Divergent

variable {p q : T} {X : T → Prop}

theorem trials (h : NamedEquiv (SA X) p q) (s : Nat → T) (l : List T) :
    SA X (spine (p.sub s) l) ↔ SA X (spine (q.sub s) l) := by
  let n := max (width p) (width q)
  have access (a : T) (b : a.Scoped n) :
      Hs ((trial n s l).fill a id) (spine (a.sub s) l) := by
    rw [trial,Context.supplied,spine_append,wrap_eq b]
    exact (supply_head a n s (.inl b)).spine l
  exact (sa_head (access p (scope_width (Nat.le_max_left _ _)))).symm.trans
    ((((named_equiv (.active X)).mp h) _).trans
      (sa_head (access q (scope_width (Nat.le_max_right _ _)))))

theorem drop (b : ¬ CanLam p) (l : List T) (a : SA X (spine p l)) : SA X p := by
  induction l generalizing p with
  | nil => exact a
  | cons u l ih => exact ((permanent b).mp (ih (app_not_lam b) a)).1

theorem weakSide (d : Ber.Enumerable X) (b : ¬ Weak p) (w : Weak q) :
    NamedEquiv (SA X) p q ↔ PassivePair X p q := by
  refine ⟨fun e => ?_,PassivePair.equivalent⟩
  obtain ⟨u,r,f|⟨a,rfl⟩⟩ := w
  · exact (separatesNeutral d b ⟨_,r,f⟩ e).elim
  have left : Inert X p := by
    intro s l live
    have act := (necessary e).2 s |>.mp (drop (neverLam b s) l live)
    exact activeDiverges act ⟨_,r.sub s,.inr ⟨_,rfl⟩⟩
  exact ⟨left,fun s l live => left s l ((trials e s l).mpr live),(necessary e).1⟩

def Signal (X : T → Prop) (p q : T) :=
  ¬ Weak p ∧ Weak q ∧ (¬ Probe X p q ∨ ¬ Inert X p ∨ ¬ Inert X q)

theorem signalIff (d : Ber.Enumerable X) :
    Signal X p q ↔ ¬ Weak p ∧ Weak q ∧ ¬ NamedEquiv (SA X) p q := by
  unfold Signal
  refine and_congr_right fun b => and_congr_right fun w => ?_
  rw [weakSide d b w]
  constructor
  · rintro (n|n|n) k
    · exact n k.probe
    · exact n k.left
    · exact n k.right
  · intro no
    exact Classical.byContradiction fun h => no
      ⟨Classical.byContradiction fun n => h (.inr (.inl n)),
       Classical.byContradiction fun n => h (.inr (.inr n)),
       Classical.byContradiction fun n => h (.inl n)⟩

def Witness (X : T → Prop) (p q : T) :=
  (¬ Weak p ∨ ¬ Weak q) ∧ ¬ NamedEquiv (SA X) p q

def Starts (X : T → Prop) (p q : T) :=
  Enter X p q ∨ Signal X p q ∨ Signal X q p

def Cancels (X : T → Prop) (p q : T) :=
  ¬ Weak p ∧ ¬ Weak q ∧ Leave X p q

theorem witnessIff (d : Ber.Enumerable X) :
    Witness X p q ↔ Starts X p q ∧ ¬ Cancels X p q := by
  have flip : NamedEquiv (SA X) q p ↔ NamedEquiv (SA X) p q :=
    ⟨fun h C => (h C).symm,fun h C => (h C).symm⟩
  have e := difference (M := p) (N := q) (X := X)
  unfold Restricted at e
  unfold Witness Starts Cancels
  rw [signalIff d,signalIff d,flip]
  have both : Enter X p q → ¬ Weak p ∧ ¬ Weak q := fun h => ⟨h.1,h.2.1⟩
  grind

end TLCA18.Mixed
