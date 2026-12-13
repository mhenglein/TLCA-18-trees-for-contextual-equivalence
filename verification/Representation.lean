import Basis
import Obstructions

/-! Algebraic recognition of beta-extending theories. Context quantifiers
    occur in the theorem being tested, not in the algebraic criterion. -/
namespace TLCA18.Representation
open Interaction T Obstructions Basis

def bindName (x : Nat) (p : T) := lam (p.ren (enter x id))

structure Congruence (E : Theory) : Prop where
  refl : ∀ p, E p p
  sym : ∀ {p q}, E p q → E q p
  trans : ∀ {p q r}, E p q → E q r → E p r
  left : ∀ {p q}, E p q → ∀ a, E (p ⬝ a) (q ⬝ a)
  right : ∀ {p q}, E p q → ∀ a, E (a ⬝ p) (a ⬝ q)
  bind : ∀ {p q}, E p q → ∀ x, E (bindName x p) (bindName x q)

def Includes (E F : Theory) := ∀ {p q}, E p q → F p q
def Respects (E : Theory) (P : T → Prop) := ∀ {p q}, E p q → (P p ↔ P q)

/-- A root-active base with a finite list of permanent arguments in Y. -/
def profile (Y : T → Prop) (p : T) := ∃ l, Floor p l ∧ ∀ a ∈ l, Y a

/-- On the quotient by E, the designated classes must be defined
    consistently and no proper further congruence can preserve the test. -/
structure Admissible (E : Theory) (Y : T → Prop) : Prop where
  classes : Respects E Y
  test : Respects E (profile Y)
  maximal : ∀ F, Congruence F → Includes E F → Respects F (profile Y) → Includes F E

variable {E F : Theory} {X Y P : T → Prop} {p q : T}

theorem renameEnv (C : Context) (p : T) (ρ σ : Nat → Nat) :
    (C.named p ρ).ren σ = C.named p (fun i => σ (ρ i)) := by
  induction C generalizing ρ σ with
  | hole => exact ren_ren _ _ _
  | left _ _ ih => simp only [Context.named,T.ren,ih,ren_ren]
  | right _ _ ih => simp only [Context.named,T.ren,ih,ren_ren]
  | bind x _ ih =>
    simp only [Context.named,T.ren,ih]
    have e : (fun i => upRen σ (enter x ρ i)) = enter x (fun i => σ (ρ i)) := by
      funext i
      by_cases h : i = x <;> simp [enter,h,upRen]
    rw [e]

theorem ordinary (C : Context) (p : T) (ρ : Nat → Nat) :
    (C.named p id).ren ρ = C.named p ρ := renameEnv _ _ _ _

theorem plug (h : Congruence E) (e : E p q) (C : Context) :
    E (C.named p id) (C.named q id) := by
  induction C with
  | hole => simpa only [Context.named,ren_id] using e
  | left _ _ ih => exact h.left ih _
  | right _ _ ih => exact h.right ih _
  | bind x _ ih =>
    simpa only [bindName,ordinary,Context.named] using h.bind ih x

def compose (D : Context) : Context → Context
  | .hole => D
  | .bind x C => .bind x (compose D C)
  | .left C a => .left (compose D C) a
  | .right a C => .right a (compose D C)

theorem nested (C D : Context) (p : T) (ρ) :
    C.named (D.named p id) ρ = (compose D C).named p ρ := by
  induction C generalizing ρ <;> simp_all only [compose,Context.named,ordinary]

theorem lift (e : NamedEquiv P p q) (D : Context) :
    NamedEquiv P (D.named p id) (D.named q id) := by
  intro C
  rw [nested,nested]
  exact e _

theorem compatible (P : T → Prop) : Congruence (NamedEquiv P) where
  refl _ _ := Iff.rfl
  sym h C := (h C).symm
  trans h g C := (h C).trans (g C)
  left e a := by simpa only [Context.named,ren_id] using lift e (.left .hole a)
  right e a := by simpa only [Context.named,ren_id] using lift e (.right a .hole)
  bind e x := lift e (.bind x .hole)

theorem sound (h : Congruence E) (g : Respects E P) : Includes E (NamedEquiv P) :=
  fun {_ _} e c => g (plug h e c)

theorem observes (P : T → Prop) : Respects (NamedEquiv P) P :=
  fun {_ _} h => by simpa only [Context.named,ren_id] using h .hole

theorem profileEq (X : T → Prop) : profile (Reaches X) = SA X := by
  funext p
  exact propext floor_iff.symm

theorem criterion (h : Congruence E) :
    Represents E X ↔ Admissible E (Reaches X) := by
  constructor
  · intro r
    constructor
    · intro p q e
      simpa only [Context.named,ren_id,channel] using (r p q).mp e (.right loop .hole)
    · rw [profileEq]
      exact fun {_ _} e => observes _ ((r _ _).mp e)
    · intro F c _ g p q e
      rw [profileEq] at g
      exact (r _ _).mpr (sound c g e)
  · intro a
    have m : Includes (NamedEquiv (profile (Reaches X))) E := a.maximal _ (compatible _) (sound h a.test) (observes _)
    intro p q
    rw [← profileEq]
    exact ⟨fun e => sound h a.test e,fun e => m e⟩

/-- Only these two predicates on the data are needed. The program
    transformation in each direction is given below. -/
def Data (E : Theory) (Y : T → Prop) (b : Programs) :=
  Describes b Y ∧ Admissible E Y

theorem extract (h : Congruence E) (x : T → Bool)
    (r : Represents E (pred x)) :
    Data E (Reaches (pred x)) (present x) :=
  ⟨presentOk x,(criterion h).mp r⟩

theorem realize (h : Congruence E) (beta : Includes BEqv E)
    {b : Programs} (g : Data E Y b) : Represents E (pred (accept b)) := by
  have s : Saturated Y := fun {_ _} d => g.2.classes (beta d.eqv)
  apply (criterion h).mpr
  rw [recoverBasis g.1 s]
  exact g.2

theorem roundTrip (h : Congruence E) (beta : Includes BEqv E)
    (x : T → Bool) (r : Represents E (pred x)) :
    Reaches (pred (accept (present x))) = Reaches (pred x) := by
  have g := extract h x r
  exact recoverBasis g.1 (fun d => g.2.classes (beta d.eqv))

/-! A concrete inhabited case. -/
theorem betaCongruence : Congruence BEqv where
  refl := BEqv.refl
  sym := BEqv.symm
  trans := BEqv.trans
  left := BEqv.left
  right := BEqv.right
  bind h x := (h.ren (enter x id)).lam

theorem twinsData : Data BEqv (Reaches Universal.twins) (present (Universal.accepts id)) :=
  extract betaCongruence _ (fun _ _ => ((Classification.classify _).mpr
    Classification.twinCriteria _ _).symm)

theorem rebuilt :
    Represents BEqv (pred (accept (present (Universal.accepts id)))) :=
  realize betaCongruence (fun h => h) twinsData

end TLCA18.Representation
