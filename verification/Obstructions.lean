import Classification

/-! Two unavoidable distinctions. They apply to any parameter, even one
    with undecidable membership and without return. -/
namespace TLCA18.Obstructions
open Interaction T

abbrev Theory := T → T → Prop
def Represents (E : Theory) (X : T → Prop) :=
  ∀ p q, E p q ↔ NamedEquiv (SA X) p q

def eta (p : T) := lam (p.ren Nat.succ ⬝ .var 0)

variable {p q : T} {X : T → Prop} {E : Theory}

theorem seesLoop (h : NamedEquiv (SA X) loop p) : SA X p := by
  have g := h .hole
  simp only [Context.named,ren_id] at g
  exact g.mp ⟨_,.refl,.root loop_root⟩

theorem noEta (h : E loop (eta loop)) : ¬ Represents E X := by
  intro r
  have a := seesLoop ((r _ _).mp h)
  exact (floor_iff.mp a).elim fun _ g => g.1.noLam ⟨_,.refl⟩

/-- The only head step appends I. -/
def grower := lam (.var 0 ⬝ .var 0 ⬝ ident)
def grow := grower ⬝ grower

theorem growClosed : grow.Closed := by simp [grow,grower,ident,Closed,Scoped]

theorem growStep : H grow (grow ⬝ ident) := by
  have c : ident.Closed := (Mode.probes .weak).1
  have g : H grow ((.var 0 ⬝ .var 0 ⬝ ident).inst grower) := .root
  simpa only [inst,T.sub_app,c.sub,T.sub,ext,grow] using g

theorem noFloor {l} (g : Floor grow l) : False := by
  have h := g.unique (Floor.push (.step growStep .refl) g)
  have k := congrArg List.length h
  simp at k

inductive Chain : T → Prop
  | first : Chain grow
  | next {t : T} : Chain t → Chain (t ⬝ ident)

theorem application (h : Chain p) : ∃ u v, p = u ⬝ v := by cases h <;> exact ⟨_,_,rfl⟩

theorem notNeutral (h : Chain p) : ¬ Neutral p := by
  induction h with
  | first => intro a; cases a with | app b => cases b
  | next _ ih => intro a; cases a with | app b => exact ih b

theorem nextChain (h : Chain p) (g : Beta p q) : Chain q := by
  have n : Normal grower :=
    .lam (.app (.app (.var _)) (.app (.var _) (.var _) (.var _)) (.lam (.var _)))
  induction h generalizing q with
  | first =>
    cases g with
    | root =>
      have x := (H.root (b := .var 0 ⬝ .var 0 ⬝ ident) (u := grower)).det growStep
      rw [x]
      exact .next .first
    | left r => rw [n.rigid r.parallel.red]; exact .first
    | right r => rw [n.rigid r.parallel.red]; exact .first
  | next h ih =>
    cases g with
    | root => obtain ⟨_,_,e⟩ := application h; cases e
    | left r => exact .next (ih r)
    | right r =>
      have a : Normal ident := .lam (.var _)
      rw [a.rigid r.parallel.red]
      exact .next h

theorem noWeak : ¬ Weak grow := by
  rintro ⟨_,r,g⟩
  have all {p q} (h : Steps Beta p q) (a : Chain p) : Chain q := by
    induction h with
    | refl => exact a
    | step d _ ih => exact ih (nextChain a d)
  have h := all (reduction.mp r) .first
  rcases g with a | ⟨_,rfl⟩
  · exact notNeutral h a
  · obtain ⟨_,_,e⟩ := application h
    cases e

theorem noActivity (X : T → Prop) : ¬ SA X grow := by
  intro h
  obtain ⟨_,g,_⟩ := floor_iff.mp h
  exact noFloor g

/-- Any equivalence identifying all terms without weak head normal form
    fails, including ordinary Lévy–Longo equality. -/
def WeakBottom (E : Theory) := ∀ {p q}, ¬ Weak p → ¬ Weak q → E p q

theorem noWeakBottom (h : WeakBottom E) : ¬ Represents E X := by
  intro r
  exact noActivity X (seesLoop ((r _ _).mp (h (loop_stack []).noWeak noWeak)))

/-- Ordinary head normal forms have a variable head after finitely many
    leading lambdas. This is different from Peng's head *activity*. -/
inductive HNF : T → Prop
  | varHead {p : T} : Neutral p → HNF p
  | bind {p : T} : HNF p → HNF (.lam p)

def HeadBottom (E : Theory) :=
  ∀ {p q}, ¬ Reaches HNF p → ¬ Reaches HNF q → E p q

theorem weakOfHead (h : Reaches HNF p) : Weak p := by
  obtain ⟨_,g,a⟩ := h
  cases a with
  | varHead n => exact ⟨_,g,.inl n⟩
  | bind => exact ⟨_,g,.inr ⟨_,rfl⟩⟩

theorem noHeadBottom (h : HeadBottom E) : ¬ Represents E X :=
  noWeakBottom (E := E) (fun {_ _} a b => h (a ∘ weakOfHead) (b ∘ weakOfHead))

end TLCA18.Obstructions
