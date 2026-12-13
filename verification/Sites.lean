import Levels

/-! Count the selected sites of a simultaneous edit. Interpolation works
    on the reachability closure. Literal members need separate analysis. -/
namespace TLCA18.Sites
open Interaction T Universal Classification

inductive Cuts (A B : T) : Nat → T → T → Prop
  | keep (p : T) : Cuts A B 0 p p
  | lam {n p q} : Cuts A B n p q → Cuts A B n (.lam p) (.lam q)
  | app {n m p q u v} : Cuts A B n p q → Cuts A B m u v →
      Cuts A B (n+m) (p ⬝ u) (q ⬝ v)
  | cut {p} : Red A p → Cuts A B 1 p B

def Escape (X : T → Prop) (n : Nat) (A B : T) :=
  ∃ p q k, X p ∧ Cuts A B k p q ∧ k ≤ n ∧ ¬ Reaches X q

def Enough (X : T → Prop) (n : Nat) :=
  ∀ {A B : T}, A.Closed → B.Closed → ¬ (A ≋ B) → Escape X n A B ∨ Escape X n B A

variable {A B p q u v : T} {m n k : Nat} {X : T → Prop}

theorem erase (h : Cuts A B n p q) : Edit A B p q := by
  induction h with
  | keep => exact .refl _
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r
  | cut d => exact .replace d

theorem count (h : Edit A B p q) : ∃ n, Cuts A B n p q := by
  induction h with
  | var => exact ⟨_,.keep _⟩
  | lam _ ih => obtain ⟨_,d⟩ := ih; exact ⟨_,.lam d⟩
  | app _ _ l r =>
    obtain ⟨_,a⟩ := l
    obtain ⟨_,b⟩ := r
    exact ⟨_,.app a b⟩
  | replace d => exact ⟨_,.cut d⟩

theorem sequence (h : Cuts A B n p q) : Steps (Cuts A B 1) p q := by
  induction h with
  | keep => exact .refl
  | lam _ ih => exact ih.map T.lam fun g => .lam g
  | @app _ _ p q u v _ _ l r =>
    exact (l.map (· ⬝ u) (fun g => .app g (.keep _))).trans
      (r.map (q ⬝ ·) fun g => .app (.keep _) g)
  | cut d => exact .step (.cut d) .refl

theorem one (d : Escapes X A B) : Escape (Reaches X) 1 A B := by
  obtain ⟨p,q,x,e,miss⟩ := d
  obtain ⟨_,h⟩ := count e
  apply Classical.byContradiction
  intro no
  have next {u v} (g : Cuts A B 1 u v) (a : Reaches X u) : Reaches X v := by
    apply Classical.byContradiction
    intro b
    exact no ⟨_,_,_,a,g,Nat.le_refl _,fun ⟨_,r,z,t,k⟩ => b ⟨z,r.trans t,k⟩⟩
  have go {u v} (g : Steps (Cuts A B 1) u v) : Reaches X u → Reaches X v := by
    induction g with
    | refl => exact id
    | step f _ ih => exact fun a => ih (next f a)
  exact miss (go (sequence h) ⟨_,.refl,x⟩)

theorem singleOnClosure (h : Recovers X) : Enough (Reaches X) 1 :=
  fun a b ne => (h.separates a b ne).imp one one

theorem sufficient (h : Enough X n) : Separates X := by
  have forget {A B} : Escape X n A B → Escapes X A B :=
    fun ⟨_,_,_,x,e,_,miss⟩ => ⟨_,_,x,erase e,miss⟩
  exact fun {_ _} a b ne => (h a b ne).imp forget forget

theorem pure (e : Cuts A B 0 p q) : q = p := by
  have aux {k p q} (h : Cuts A B k p q) (d : k = 0) : q = p := by
    induction h with
    | keep => rfl
    | lam _ ih => rw [ih d]
    | app _ _ l r => rw [l (by omega),r (by omega)]
    | cut => contradiction
  exact aux e rfl

theorem monotone (h : Enough X n) (le : n ≤ m) : Enough X m := by
  have lift {A B} : Escape X n A B → Escape X m A B :=
    fun ⟨_,_,_,x,e,l,t⟩ => ⟨_,_,_,x,e,Nat.le_trans l le,t⟩
  exact fun {_ _} a b ne => (h a b ne).imp lift lift

theorem closure : Recovers X ↔ Returns X ∧ Enough (Reaches X) 1 := by
  refine ⟨fun h => ⟨h.returns,singleOnClosure h⟩,?_⟩
  rintro ⟨s,e⟩
  have r : Returns (Reaches X) :=
    fun {_ _} a g => ⟨_,.refl,s.forward g a⟩
  have k := criterion_direct r (sufficient e)
  have eq : Reaches (Reaches X) = Reaches X := by
    funext p
    exact propext ⟨fun ⟨_,d,t,f,h⟩ => ⟨t,d.trans f,h⟩,fun x => ⟨_,.refl,x⟩⟩
  unfold Direct at k
  rw [eq] at k
  exact Direct.recovers k

end TLCA18.Sites
