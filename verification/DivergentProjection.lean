import DivergentEnumeration

/-! Project the restricted comparison. Handle a weak head result on
the unsuccessful side separately. -/
namespace TLCA18.Divergent
open Interaction T Index Oracle Ber

variable {p q : T} {X : T → Prop}

theorem changeNames (C : Context) (ρ τ : Nat → Nat) :
    ∃ D : Context, ∀ p : T, (C.fill p ρ).ren τ = D.fill p (fun i => τ (ρ i)) := by
  induction C generalizing ρ τ with
  | hole => exact ⟨.hole,fun _ => ren_ren _ _ _⟩
  | left _ t ih =>
    obtain ⟨D,d⟩ := ih ρ τ
    exact ⟨.left D (t.ren τ),fun p => congrArg (· ⬝ t.ren τ) (d p)⟩
  | right t _ ih =>
    obtain ⟨D,d⟩ := ih ρ τ
    exact ⟨.right (t.ren τ) D,fun p => congrArg (t.ren τ ⬝ ·) (d p)⟩
  | bind x _ ih =>
    obtain ⟨D,d⟩ := ih (enter x ρ) (upRen τ)
    have e : (fun i => upRen τ (enter x ρ i)) = enter x (fun i => τ (ρ i)) := by
      funext i
      by_cases h : i = x <;> simp [enter,h]
    refine ⟨.bind x D,fun p => ?_⟩
    rw [Context.fill,ren_lam,d,e,Context.fill]

theorem compose (C D : Context) (ρ : Nat → Nat) :
    ∃ E : Context, ∀ p : T, D.fill (C.fill p id) ρ = E.fill p ρ := by
  induction D generalizing ρ with
  | hole => exact changeNames C id ρ
  | bind x _ ih =>
    obtain ⟨E,e⟩ := ih (enter x ρ)
    exact ⟨.bind x E,fun p => congrArg lam (e p)⟩
  | left _ t ih =>
    obtain ⟨E,e⟩ := ih ρ
    exact ⟨.left E t,fun p => congrArg (· ⬝ t) (e p)⟩
  | right t _ ih =>
    obtain ⟨E,e⟩ := ih ρ
    exact ⟨.right t E,fun p => congrArg (t ⬝ ·) (e p)⟩

theorem congruence (h : NamedEquiv (SA X) p q) (C : Context) :
    NamedEquiv (SA X) (C.fill p id) (C.fill q id) := by
  apply (named_equiv (.active X)).mpr
  intro D
  obtain ⟨E,e⟩ := compose C D id
  rw [e,e]
  exact (named_equiv (.active X)).mp h E

def Mixed (X : T → Prop) (p q : T) := (SA X p ∧ Weak q) ∨ (SA X q ∧ Weak p)

def Across (A : T → T → Prop) (p q : T) (n : Nat) :=
  A ((context (read n)).fill p id) ((context (read n)).fill q id)

theorem splitIff :
    ¬ NamedEquiv (SA X) p q ↔
      (∃ n, Across (Mixed X) p q n) ∨ ∃ n, Across (Restricted X) p q n := by
  have base (t u : T) (h : NamedEquiv (SA X) t u) : SA X t ↔ SA X u := by
    simpa only [Context.named,ren_id] using h .hole
  constructor
  · intro h
    apply Classical.byContradiction
    intro fail
    apply h
    apply (named_equiv (.active X)).mpr
    apply encodedContexts.mpr
    intro n
    let C := context (read n)
    have m : ¬ Mixed X (C.fill p id) (C.fill q id) := fun d => fail (.inl ⟨n,d⟩)
    have r : ¬ Restricted X (C.fill p id) (C.fill q id) := fun d => fail (.inr ⟨n,d⟩)
    have eq (a : ¬ Weak (C.fill p id)) (b : ¬ Weak (C.fill q id)) :=
      base _ _ (Classical.byContradiction fun z => r ⟨a,b,z⟩)
    constructor
    · intro a
      exact (eq (activeDiverges a) (fun b => m (.inl ⟨a,b⟩))).mp a
    · intro b
      exact (eq (fun a => m (.inr ⟨b,a⟩)) (activeDiverges b)).mpr b
  · rintro (⟨n,h⟩|⟨n,h⟩) e
    · have a := base _ _ (congruence e (context (read n)))
      rcases h with ⟨x,y⟩|⟨x,y⟩
      · exact activeDiverges (a.mp x) y
      · exact activeDiverges (a.mpr x) y
    · exact h.2.2 (congruence e _)

/-- An independent numerical condition on a degree representative F.
U is decidable relative to F and a difference of two sets c.e. in 0″. -/
def Projects (F : Pred) :=
  Reduces first F ∧ ∃ C U A B : Pred, CE second C ∧ Reduces U F ∧
    CE second A ∧ CE second B ∧
    (∀ n, U n ↔ A n ∧ ¬ B n) ∧ ∀ i, F i ↔ C i ∨ ∃ j, U (pair i j)

def leftInput (n : Nat) : T := read (L n)
def rightInput (n : Nat) : T := read (R n)

def inside (p : Nat → T) (z : Nat) := (context (read (R z))).fill (p (L z)) id

theorem insideP {p : Nat → T} (h : P p) : P (inside p) :=
  fillP.comp (P.self.rightN.decode.mk (h.comp P.self.leftN))

theorem doubleNeg (F : Pred) : neg (neg F) = F := by funext i; simp [neg]

theorem subproblem {a b : Nat → T} (x : P a) (y : P b) (X : T → Prop) :
    Reduces (fun n => Restricted X (a n) (b n)) (neg (Spectrum.decision X)) := by
  let F := neg (Spectrum.decision X)
  have k : Reduces first F := (Spectrum.firstBound X).trans (by
    have h := (Reduces.refl F).flip
    unfold F at h
    rw [doubleNeg] at h
    exact h)
  have g : Reduces (fun n => ¬ NamedEquiv (SA X) (a n) (b n)) F :=
    (Reduces.refl F).pre (x.encode.pairing y.encode) (by
      simp [F,neg,Spectrum.decision,AtPair])
  constructor
  · exact ce_iff.mpr (((refuse (weakCost x)).change k).and
      (((refuse (weakCost y)).change k).and (ce_iff.mp g.1)))
  · apply ce_iff.mpr
    apply (((liftSemi (weakCost x)).change k).or
      (((liftSemi (weakCost y)).change k).or (ce_iff.mp g.2))).congr
    intro n
    unfold neg Restricted
    grind

theorem projects (d : Enumerable X) : Projects (neg (Spectrum.decision X)) := by
  have a : P leftInput := P.self.leftN.decode
  have b : P rightInput := P.self.rightN.decode
  let x := inside leftInput
  let y := inside rightInput
  have i : P x := insideP a
  have j : P y := insideP b
  let C := fun n => ∃ t, Mixed X (x (pair n t)) (y (pair n t))
  have u : Semi second (fun n => Mixed X (x n) (y n)) :=
    ((activityCost d i).and (liftSemi (liftSemi (weakCost j)))).or
      ((activityCost d j).and (liftSemi (liftSemi (weakCost i))))
  have v : CE second C := ce_iff.mpr (project (q := fun n t => Mixed X (x (pair n t)) (y (pair n t)))
    (u.comp (P.self.fst.pairing P.self.snd)))
  have r := (Reduces.refl (neg (Spectrum.decision X))).flip
  rw [doubleNeg] at r
  refine ⟨(Spectrum.firstBound X).trans r,C,_,_,_,v,subproblem i j X,
    ce_iff.mpr (enterCost d i j),ce_iff.mpr (leaveCost d i j),fun _ => difference,fun n => ?_⟩
  simpa only [C,x,y,inside,leftInput,rightInput,neg,Spectrum.decision,AtPair,left,right,Across]
    using (splitIff (X := X) (p := leftInput n) (q := rightInput n))

def Difference (B U : Pred) :=
  ∃ A D : Pred, CE B A ∧ CE B D ∧ ∀ n, U n ↔ A n ∧ ¬ D n

theorem Difference.toJump {B U} (h : Difference B U) : Reduces U (jump B) := by
  obtain ⟨A,D,a,d,e⟩ := h
  constructor
  · exact ce_iff.mpr (((ce_iff.mp a.leJump.1).and
      (ce_iff.mp d.leJump.2)).congr (fun n => (e n).symm))
  · apply ce_iff.mpr
    apply ((ce_iff.mp a.leJump.2).or (ce_iff.mp d.leJump.1)).congr
    intro n
    simp only [neg,e]
    grind

/-- Any degree escaping the second jump has a nontrivial lower
degree of the indicated form. It can equal the original degree. -/
theorem Projects.below {F : Pred} (h : Projects F) (high : ¬ Reduces F second) :
    ∃ U, Difference second U ∧ Reduces U F ∧ ¬ Reduces U second := by
  obtain ⟨_,C,U,A,B,c,u,a,b,d,r⟩ := h
  by_cases v : Reduces U second
  · have f : CE second F := by
      apply ce_iff.mpr
      apply ((ce_iff.mp c).or (project (q := fun i j => U (pair i j))
        ((ce_iff.mp v.1).comp (P.self.fst.pairing P.self.snd)))).congr
      exact fun n => (r n).symm
    have y : CE second (fun _ => False) :=
      ce_iff.mpr ((basic (P.const false)).congr (fun _ => by simp))
    exact ⟨F,⟨_,_,f,y,fun _ => by simp⟩,Reduces.refl _,high⟩
  · exact ⟨U,⟨A,B,a,b,d⟩,u,v⟩

end TLCA18.Divergent
