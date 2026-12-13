import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Apply
import Coding

/-! Closed lambda realizers. Substitution into a closed argument leaves
it fixed. Weak head expansion suffices for every composition rule. -/
namespace TLCA18.Realizer
open Interaction T

class Model (α : Type) where
  holds : α → T → Prop
  back : ∀ {a t u}, Hs t u → holds a u → holds a t

export Model (holds)

variable {α β γ : Type} [Model α] [Model β] [Model γ] {p q : T}

def Real (a : α) : Prop := ∃ p : T, p.Closed ∧ holds a p

instance arrow : Model (α → β) where
  holds f p := ∀ {x q}, T.Closed q → holds x q → holds (f x) (p ⬝ q)
  back d h := fun c a => Model.back (d.left _) (h c a)

theorem Real.ap {f : α → β} {x : α} (h : Real f) (k : Real x) : Real (f x) := by
  obtain ⟨_,c,d⟩ := h
  obtain ⟨_,a,b⟩ := k
  exact ⟨_,c.app a,d a b⟩

def fstK := lam (lam (.var 1))
def sndK := lam (lam (.var 0))
def comb := lam (lam (lam (.var 2 ⬝ .var 0 ⬝ (.var 1 ⬝ .var 0))))

theorem fstRun (a : p.Closed) (q) : Hs (fstK ⬝ p ⬝ q) p := by
  refine .step (.left .root) (.step .root ?_)
  simp only [inst,T.sub,up,ext,a.ren,a.sub]
  exact .refl

theorem sndRun (p q) : Hs (sndK ⬝ p ⬝ q) q := .step (.left .root) (.step .root .refl)

theorem combRun (a : p.Closed) (b : q.Closed) (u) :
    Hs (comb ⬝ p ⬝ q ⬝ u) (p ⬝ u ⬝ (q ⬝ u)) := by
  refine .step (.left (.left .root)) (.step (.left .root) (.step .root ?_))
  simp only [inst,T.sub,up,ext,T.ren,a.ren,a.sub,b.ren,b.sub]
  exact .refl

theorem Real.id : Real (fun x : α => x) :=
  ⟨ident,(Mode.probes .weak).1,fun _ h => Model.back H.root.hs h⟩

theorem Real.const {b : β} (h : Real b) : Real (fun _ : α => b) := by
  obtain ⟨p,c,d⟩ := h
  exact ⟨fstK ⬝ p,(show fstK.Closed from by simp [fstK,Closed,Scoped]).app c,fun _ _ => Model.back (fstRun c _) d⟩

theorem Real.combine {f : α → β → γ} {g : α → β}
    (h : Real f) (k : Real g) : Real (fun x => f x (g x)) := by
  obtain ⟨p,c,d⟩ := h
  obtain ⟨q,a,b⟩ := k
  refine ⟨comb ⬝ p ⬝ q,((show comb.Closed from by simp [comb,Closed,Scoped]).app c).app a,?_⟩
  intro x u l r
  exact Model.back (combRun c a _) (d l r (a.app l) (b l r))

def dual (p q : T) := lam (.var 0 ⬝ p ⬝ q)

instance product : Model (α × β) where
  holds x p := ∃ a b, T.Closed a ∧ T.Closed b ∧ holds x.1 a ∧ holds x.2 b ∧ Hs p (dual a b)
  back d := fun ⟨_,_,c,k,r,t,e⟩ => ⟨_,_,c,k,r,t,d.trans e⟩

theorem dualClosed (a : p.Closed) (b : q.Closed) : (dual p q).Closed :=
  ⟨⟨Nat.zero_lt_succ _,a.scoped 1⟩,b.scoped 1⟩

theorem dualRun (a : p.Closed) (b : q.Closed) (u) :
    Hs (dual p q ⬝ u) (u ⬝ p ⬝ q) := by
  refine .step .root ?_
  simp only [inst,T.sub,ext,a.sub,b.sub]
  exact .refl

def tuple := lam (lam (lam (.var 0 ⬝ .var 2 ⬝ .var 1)))
def lcurry := lam (lam (lam (.var 2 ⬝ lam (.var 0 ⬝ .var 2 ⬝ .var 1))))

theorem Real.pair : Real (@Prod.mk α β) := by
  refine ⟨tuple,by simp [tuple,Closed,Scoped],?_⟩
  intro x p a r y q b t
  refine ⟨p,q,a,b,r,t,.step (.left .root) (.step .root ?_)⟩
  simp only [inst,T.sub,up,ext,T.ren,a.ren,a.sub,b.ren]
  exact .refl

theorem Real.curry {f : α → β → γ} (h : Real (fun x : α × β => f x.1 x.2)) :
    Real f := by
  obtain ⟨k,c,d⟩ := h
  refine ⟨lcurry ⬝ k,(show lcurry.Closed from by simp [lcurry,Closed,Scoped]).app c,?_⟩
  intro x p a r y q b t
  apply Model.back _ (d (x := (x,y)) (dualClosed a b) ⟨p,q,a,b,r,t,.refl⟩)
  refine .step (.left (.left .root)) (.step (.left .root) (.step .root ?_))
  simp only [inst,T.sub,up,ext,T.ren,a.ren,a.sub,b.ren,c.ren,c.sub]
  exact .refl

theorem Real.fst : Real (@Prod.fst α β) := by
  refine ⟨lam (.var 0 ⬝ fstK),by simp [fstK,Closed,Scoped],?_⟩
  intro x t _ h
  obtain ⟨p,q,a,b,r,_,d⟩ := h
  exact Model.back (.step .root ((d.left fstK).trans ((dualRun a b _).trans (fstRun a _)))) r

theorem Real.snd : Real (@Prod.snd α β) := by
  refine ⟨lam (.var 0 ⬝ sndK),by simp [sndK,Closed,Scoped],?_⟩
  intro x t _ h
  obtain ⟨p,q,a,b,_,r,d⟩ := h
  exact Model.back (.step .root ((d.left sndK).trans ((dualRun a b _).trans (sndRun _ _)))) r

/- Assemble proofs of definability from the displayed primitives. The
only rules are application, abstraction via products, and S, K, I. -/
open Lean Meta Elab Tactic in
elab "assemble" "[" ts:term,* "]" : tactic => do
  let rest := (← getGoals).tail!
  setGoals [← getMainGoal]
  while !(← getGoals).isEmpty do
    let g ← getMainGoal
    let target := (← instantiateMVars (← g.getType)).cleanupAnnotations.headBeta
    unless target.isAppOf ``Real do throwError "expected a Real goal, found {target}"
    let v := target.appArg!.headBeta.cleanupAnnotations
    let rule := match v with
    | .lam _ _ body _ =>
      let b := body.headBeta.cleanupAnnotations
      if b.isBVar then some ``Real.id
      else if !b.hasLooseBVar 0 then some ``Real.const
      else if b.isLambda then some ``Real.curry
      else if b.isApp then some ``Real.combine
      else none
    | _ => none
    if let some name := rule then
      replaceMainGoal (← g.apply (mkConst name))
    else
      evalTactic (← `(tactic| with_reducible first
        | assumption
        | exact Real.id
        | exact Real.pair
        | exact Real.fst
        | exact Real.snd
        $[| exact $ts]*
        | apply Real.ap))
  setGoals rest

instance bit : Model Bool where
  holds b p := ∀ {u v : T}, u.Closed → v.Closed → Hs (p ⬝ u ⬝ v) (if b then u else v)
  back d h := fun a b => ((d.left _).left _).trans (h a b)

theorem Real.yes : Real true :=
  ⟨fstK,by simp [fstK,Closed,Scoped],fun a _ => fstRun a _⟩

theorem Real.no : Real false :=
  ⟨sndK,by simp [sndK,Closed,Scoped],fun _ _ => sndRun _ _⟩

def select (b : Bool) (x y : α) := if b then x else y

theorem Real.select : Real (@Realizer.select α) := by
  refine ⟨ident,(Mode.probes .weak).1,?_⟩
  intro b t _ bit x u a r y v c s
  apply Model.back (((H.root (b := .var 0) (u := t)).hs.left u).left v)
  apply Model.back (bit a c)
  cases b
  · exact s
  · exact r

def foldN {α : Type} (n : Nat) (s : α → α) (z : α) : α :=
  Nat.rec z (fun _ => s) n

instance nat : Model Nat where
  holds n t := ∀ {δ : Type} [Model δ] {f : δ → δ} {s : T} {z : δ} {v : T},
    s.Closed → holds f s → v.Closed → holds z v → holds (foldN n f z) (t ⬝ s ⬝ v)
  back d h := fun a b c k => Model.back ((d.left _).left _) (h a b c k)

theorem Real.fold : Real (@foldN α) := by
  refine ⟨ident,(Mode.probes .weak).1,?_⟩
  intro n t _ h f s a b z v c k
  exact Model.back (((H.root (b := .var 0) (u := t)).hs.left s).left v) (h a b c k)

def lsuc := lam (lam (lam (.var 1 ⬝ (.var 2 ⬝ .var 1 ⬝ .var 0))))

theorem Real.succ : Real Nat.succ := by
  refine ⟨lsuc,by simp [lsuc,Closed,Scoped],?_⟩
  intro n p a d δ m f s z v b g c k
  refine Model.back ?_ (g ((a.app b).app c) (d b g c k))
  refine .step (.left (.left .root)) (.step (.left .root) (.step .root ?_))
  simp only [inst,T.sub,up,ext,T.ren,a.ren,a.sub,b.ren,b.sub]
  exact .refl

theorem iterRun (n : Nat) (a : p.Closed) (q) :
    Hs (Coding.church n ⬝ p ⬝ q) (foldN n (p ⬝ ·) q) := by
  refine .step (.left .root) (.step .root ?_)
  suffices (((Coding.iter n).sub (up (ext p var))).inst q) = foldN n (p ⬝ ·) q by
    change Hs (((Coding.iter n).sub (up (ext p var))).inst q) _
    rw [this]
    exact .refl
  induction n with
  | zero => rfl
  | succ n ih =>
    change _ = p ⬝ foldN n (p ⬝ ·) q
    simp only [Coding.iter,inst,sub_app,sub_var,up_succ,ext,a.ren,a.sub]
    exact congrArg (p ⬝ ·) ih

theorem numeral (n : Nat) : holds n (Coding.church n) := by
  intro δ m f s z v a h b g
  apply Model.back (iterRun n a v)
  induction n with
  | zero => exact g
  | succ n ih =>
    have cl : (foldN n (s ⬝ ·) v).Closed := by
      suffices ∀ k, (foldN k (s ⬝ ·) v).Closed from this n
      intro k
      induction k with
      | zero => exact b
      | succ _ t => exact a.app t
    exact h cl ih

theorem Real.num (n : Nat) : Real n := ⟨_,Coding.churchClosed n,numeral n⟩

end TLCA18.Realizer
