import Realizer

/-! Definability of finite operations used in the stage search. -/
namespace TLCA18.Realizer
open Interaction T

variable {α β γ : Type} [Model α] [Model β] [Model γ]

theorem Real.and : Real Bool.and := by
  have e : Bool.and = fun a b => Realizer.select a b false := by funext a b; cases a <;> rfl
  rw [e]
  assemble [Real.select,Real.no]

theorem Real.or : Real Bool.or := by
  have e : Bool.or = fun a b => Realizer.select a true b := by funext a b; cases a <;> rfl
  rw [e]
  assemble [Real.select,Real.yes]

theorem Real.add : Real Nat.add := by
  have e : Nat.add = fun a b => foldN b Nat.succ a := by
    funext a b
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg Nat.succ ih
  rw [e]
  assemble [Real.fold,Real.succ]

theorem Real.mul : Real Nat.mul := by
  have e : Nat.mul = fun a b => foldN b (fun x => Nat.add x a) 0 := by
    funext a b
    induction b with
    | zero => rfl
    | succ b ih => exact congrArg (fun x => Nat.add x a) ih
  rw [e]
  assemble [Real.fold,Real.add,Real.num 0]

def primitive (n : Nat) (step : Nat → α → α) (z : α) :=
  (foldN n (fun p : Nat × α => (p.1.succ,step p.1 p.2)) (0,z)).2

omit [Model α] in
theorem unfoldPrimitive (n : Nat) (s : Nat → α → α) (z : α) :
    primitive n s z = Nat.rec z s n := by
  have eq : foldN n (fun p : Nat × α => (p.1.succ,s p.1 p.2)) (0,z) = (n,Nat.rec z s n) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact congrArg (fun p : Nat × α => (p.1.succ,s p.1 p.2)) ih
  exact congrArg Prod.snd eq

theorem Real.primitive : Real (@Realizer.primitive α) := by
  unfold Realizer.primitive
  assemble [Real.num 0,Real.succ,Real.fold]

theorem Real.natRec (f : Nat → α) (s : Nat → α → α) (z : α)
    (hz : f 0 = z) (hs : ∀ n, f (n+1) = s n (f n))
    (a : Real s) (b : Real z) : Real f := by
  have e : f = fun n => Realizer.primitive n s z := by
    funext n
    rw [unfoldPrimitive]
    induction n with
    | zero => exact hz
    | succ n ih => exact (hs n).trans (congrArg (s n) ih)
  rw [e]
  assemble [Real.primitive]

def equals {α : Type} [DecidableEq α] (x y : α) := decide (x = y)

theorem Real.natEq : Real (@equals Nat _) := by
  apply Real.natRec _ (fun _ f n => Realizer.primitive n (fun k _ => f k) false)
    (fun n => foldN n (fun _ => false) true)
  · funext n
    cases n <;> simp [equals,foldN] <;> rfl
  · intro k
    funext n
    cases n <;> simp [unfoldPrimitive,equals] <;> rfl
  · assemble [Real.primitive,Real.no]
  · assemble [Real.fold,Real.no,Real.yes]

def foldL (xs : List α) (c : α → β → β) (z : β) := xs.foldr c z

instance lists : Model (List α) where
  holds xs t := ∀ {δ : Type} [Model δ] {f : α → δ → δ} {s : T} {z : δ} {v : T},
    s.Closed → holds f s → v.Closed → holds z v → holds (foldL xs f z) (t ⬝ s ⬝ v)
  back d h := fun a b c k => Model.back ((d.left _).left _) (h a b c k)

theorem Real.foldL : Real (@Realizer.foldL α β) := by
  refine ⟨ident,(Mode.probes .weak).1,?_⟩
  intro xs t _ h f s a b z v c k
  exact Model.back (((H.root (b := .var 0) (u := t)).hs.left s).left v) (h a b c k)

theorem Real.nil : Real ([] : List α) := by
  refine ⟨sndK,by simp [sndK,Closed,Scoped],?_⟩
  intro δ m f s z v _ _ _ k
  exact Model.back (sndRun s v) k

def lcons := lam (lam (lam (lam (.var 1 ⬝ .var 3 ⬝ (.var 2 ⬝ .var 1 ⬝ .var 0)))))

theorem Real.cons : Real (@List.cons α) := by
  refine ⟨lcons,by simp [lcons,Closed,Scoped],?_⟩
  intro x p a d xs q b h δ m f s z v c g l k
  refine Model.back ?_ (g a d ((b.app c).app l) (h c g l k))
  refine .step (.left (.left (.left .root))) (.step (.left (.left .root))
    (.step (.left .root) (.step .root ?_)))
  simp only [inst,T.sub,up,ext,T.ren,a.ren,a.sub,b.ren,b.sub,c.ren,c.sub]
  exact .refl

theorem Real.append : Real (fun l r : List α => l ++ r) := by
  have e : (fun l r : List α => l ++ r) = fun l r => Realizer.foldL l List.cons r := by
    funext l r
    induction l <;> simp_all [Realizer.foldL]
  rw [e]
  assemble [Real.foldL,Real.cons]

theorem Real.map : Real (@List.map α β) := by
  have e : @List.map α β = fun f l => Realizer.foldL l (fun a r => f a :: r) [] := by
    funext f l
    induction l <;> simp_all [Realizer.foldL]
  rw [e]
  assemble [Real.foldL,Real.cons,Real.nil]

theorem Real.flatMap : Real (@List.flatMap α β) := by
  have e : @List.flatMap α β = fun f l => Realizer.foldL l (fun a r => f a ++ r) [] := by
    funext f l
    induction l <;> simp_all [Realizer.foldL]
  rw [e]
  assemble [Real.foldL,Real.append,Real.nil]

theorem Real.filter : Real (@List.filter α) := by
  have e : @List.filter α = fun f l => Realizer.foldL l
      (fun a r => Realizer.select (f a) (a :: r) r) [] := by
    funext f l
    induction l <;> simp_all [Realizer.foldL,Realizer.select,List.filter]
    split <;> simp_all
  rw [e]
  assemble [Real.foldL,Real.cons,Real.nil,Real.select]

theorem Real.any : Real (@List.any α) := by
  have e : @List.any α = fun l f => Realizer.foldL l (fun a r => f a || r) false := by
    funext l f
    induction l <;> simp_all [Realizer.foldL]
  rw [e]
  assemble [Real.foldL,Real.or,Real.no]

theorem Real.mem [DecidableEq α] (h : Real (@equals α _)) :
    Real (fun (a : α) (l : List α) => decide (a ∈ l)) := by
  have e : (fun (a : α) (l : List α) => decide (a ∈ l)) =
      fun a l => l.any (equals a) := by
    funext a l
    apply Bool.eq_iff_iff.mpr
    simp [equals,List.any_eq_true]
  rw [e]
  assemble [Real.any]

theorem Real.prodEq [DecidableEq α] [DecidableEq β]
    (a : Real (@equals α _)) (b : Real (@equals β _)) : Real (@equals (α × β) _) := by
  have e : @equals (α × β) _ = fun x y => equals x.1 y.1 && equals x.2 y.2 := by
    funext x y
    cases x
    cases y
    simp [equals]
  rw [e]
  assemble [Real.and]

theorem Real.range : Real List.range := by
  apply Real.natRec _ (fun n l => l ++ [n]) []
  · rfl
  · exact fun _ => List.range_succ
  · assemble [Real.append,Real.cons,Real.nil]
  · exact Real.nil

end TLCA18.Realizer
