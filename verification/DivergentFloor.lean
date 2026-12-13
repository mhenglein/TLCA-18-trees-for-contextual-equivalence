import AllBounds

/-! Substitution on a term without a weak head form changes just the
entries of the permanent argument list. It cannot create a list. -/
namespace TLCA18.Divergent
open Interaction T

variable {p q u v M N : T} {X : T → Prop} {l r : List T} {s t : Nat → T}

theorem activeDiverges (a : SA X p) : ¬ Weak p := by
  obtain ⟨l,f,_⟩ := floor_iff.mp a
  obtain ⟨u,d,g⟩ := (floor_iff (X := AnyArg)).mpr ⟨l,f,fun _ _ => ⟨_,.refl,trivial⟩⟩
  intro w
  obtain ⟨_,h,m|⟨_,rfl⟩⟩ := (weak_red d).mp w
  · exact (g.preserve (X := AnyArg) (fun _ _ => trivial) h).notNeutral m
  · exact g.noLam ⟨_,h⟩

theorem advance (p : T) : WeakForm p ∨ ∃ u, H p u := by
  induction p with
  | var => exact .inl (.inl (.var _))
  | lam => exact .inl (.inr ⟨_,rfl⟩)
  | app _ _ ih _ =>
    rcases ih with (n|⟨_,rfl⟩)|⟨_,h⟩
    · exact .inl (.inl (.app n))
    · exact .inr ⟨_,.root⟩
    · exact .inr ⟨_,.left h⟩

theorem reflectRun (d : ¬ Weak p) (e : Hs (p.sub s) q) :
    ∃ u, Hs p u ∧ q = u.sub s := by
  generalize eq : p.sub s = a at e
  induction e generalizing p with
  | refl => exact ⟨_,.refl,eq.symm⟩
  | step h _ ih =>
    rcases advance p with f|⟨v,r⟩
    · exact (d ⟨_,.refl,f⟩).elim
    subst_vars
    obtain ⟨u,g,b⟩ := ih (fun w => d ((weak_red r.red).mpr w)) ((r.sub s).det h)
    exact ⟨_,.step r g,b⟩

theorem neverLam (d : ¬ Weak p) (s : Nat → T) : ¬ CanLam (p.sub s) := by
  rintro ⟨_,r⟩
  obtain ⟨_,h,_⟩ := r.head_lam
  obtain ⟨u,e,b⟩ := reflectRun d h
  rcases advance u with f|⟨v,k⟩
  · exact d ⟨_,e.red,f⟩
  · have z := k.sub s
    rw [← b] at z
    cases z

theorem operator (d : ¬ Weak (p ⬝ q)) (h : ¬ CanLam p) : ¬ Weak p := by
  rintro ⟨_,r,n|⟨_,rfl⟩⟩
  · exact d ⟨_,r.left q,.inl (.app n)⟩
  · exact h ⟨_,r⟩

theorem rootSub (d : ¬ Weak p) (s : Nat → T) : Root (p.sub s) ↔ Root p := by
  rw [root_iff,root_iff]
  apply not_congr
  constructor
  · intro h
    obtain ⟨_,e,g⟩ := Ber.topHead.mp h
    obtain ⟨u,r,rfl⟩ := reflectRun d e
    refine ⟨_,r.red,?_⟩
    cases u with
    | lam | var => trivial
    | app =>
      rintro ⟨_,k⟩
      exact g ⟨_,k.sub s⟩
  · rintro ⟨u,r,g⟩
    refine ⟨_,r.sub s,?_⟩
    cases u with
    | lam => trivial
    | var => exact (d ⟨_,r,.inl (.var _)⟩).elim
    | app => exact neverLam (operator (fun w => d ((weak_red r).mpr w)) g) s

theorem mapFloor (f : Floor p l) (s : Nat → T) : Floor (p.sub s) (l.map (T.sub s)) := by
  induction f with
  | root h =>
    have d := activeDiverges (X := AnyArg) ⟨_,.refl,.root h⟩
    exact .root ((rootSub d s).mpr h)
  | push e _ ih => exact .push (e.sub s) ih

theorem unmapFloor (d : ¬ Weak p) (f : Floor (p.sub s) l) :
    ∃ r, Floor p r ∧ l = r.map (T.sub s) := by
  generalize eq : p.sub s = v at f
  induction f generalizing p with
  | root h => exact ⟨[],.root ((rootSub d s).mp (eq.symm ▸ h)),rfl⟩
  | @push _ a b _ e f ih =>
    subst_vars
    obtain ⟨u,r,g⟩ := reflectRun d e
    cases u with
    | var => exact (d ⟨_,r.red,.inl (.var _)⟩).elim
    | lam => cases g
    | app x y =>
      cases g
      have no : ¬ CanLam x := by
        rintro ⟨_,k⟩
        exact f.noLam ⟨_,k.sub s⟩
      obtain ⟨z,m,rfl⟩ := ih (operator (fun w => d ((weak_red r.red).mpr w)) no) rfl
      exact ⟨_,.push r m,rfl⟩

def passes (X : T → Prop) (l : List T) (s : Nat → T) :=
  ∀ u ∈ l, Reaches X (u.sub s)

theorem onList (f : Floor p l) (s : Nat → T) :
    SA X (p.sub s) ↔ passes X l s := by
  rw [(mapFloor f s).test]
  simp [passes]

theorem onSomeList (d : ¬ Weak p) (s : Nat → T) :
    SA X (p.sub s) ↔ ∃ l, Floor p l ∧ passes X l s := by
  constructor
  · intro h
    obtain ⟨_,f,_⟩ := floor_iff.mp h
    obtain ⟨l,g,_⟩ := unmapFloor d f
    exact ⟨l,g,(onList g s).mp h⟩
  · rintro ⟨_,g,k⟩
    exact (onList g s).mpr k

end TLCA18.Divergent
