import DivergentProjection

/-! If neither input can ever succeed with a substitution and a stack,
only passive tests matter. On reaching the hole we may lose agreement
about abstractions, but both computations then fail on every stack. -/
namespace TLCA18.Mixed
open Interaction T Divergent

def FailsAll (X : T → Prop) (p : T) :=
  ∀ l, ¬ SA X (spine p l)

def Inert (X : T → Prop) (p : T) := ∀ s, FailsAll X (p.sub s)

structure PassivePair (X : T → Prop) (M N : T) : Prop where
  left : Inert X M
  right : Inert X N
  probe : Probe X M N

def Blocked (X : T → Prop) (p q : T) := FailsAll X p ∧ FailsAll X q

variable {p q u v M N : T} {X : T → Prop}

theorem Blocked.app (b : Blocked X p q) (u v : T) :
    Blocked X (p ⬝ u) (q ⬝ v) :=
  ⟨fun l => b.1 (u :: l),fun l => b.2 (v :: l)⟩

theorem Blocked.back (b : Blocked X u v) (e : Hs p u) (f : Hs q v) :
    Blocked X p q :=
  ⟨fun l w => b.1 l ((sa_head (e.spine l)).mp w),
    fun l w => b.2 l ((sa_head (f.spine l)).mp w)⟩

theorem PassivePair.symm (h : PassivePair X M N) : PassivePair X N M :=
  ⟨h.right,h.left,fun C _ _ d e => (h.probe C _ _ e d).symm⟩

inductive Shape (X : T → Prop) (M N : T) : T → T → Prop where
  | blocked {p q : T} : Blocked X p q → Shape X M N p q
  | var (i : Nat) : Shape X M N (.var i) (.var i)
  | app {p q u v : T} : Related M N p q → Related M N u v → Shape X M N (p ⬝ u) (q ⬝ v)
  | lam {p q : T} : (∀ {u v}, Related M N u v → Related M N (p.inst u) (q.inst v)) →
      Shape X M N (.lam p) (.lam q)

namespace PassivePair

theorem view (a : PassivePair X M N) (h : Related M N p q) : Shape X M N p q := by
  induction h with
  | var i => exact .var i
  | app f g => exact .app f g
  | @shared p s t r ih =>
    cases p with
    | var i => exact ih i
    | app p q => exact .app (.shared p r) (.shared q r)
    | lam b =>
      apply Shape.lam
      intro u v k
      rw [closeBody,closeBody]
      exact .shared b (by rintro (_|i); exact k; exact r i)
  | @focus C k ρ s t d b c r _ =>
    cases C with
    | hole =>
      rw [Context.fill,Context.fill,sub_ren,sub_ren]
      exact .blocked ⟨a.left _,a.right _⟩
    | left C z => exact .app (.focus C d b c r) (.shared z r)
    | right z C => exact .app (.shared z r) (.focus C d b c r)
    | bind x C =>
      apply Shape.lam
      intro u v j
      rw [closeBody,closeBody]
      exact .focus C (d.bind x) (b.extend u) (c.extend v)
        (by rintro (_|i); exact j; exact r i)

theorem step (a : PassivePair X M N) (h : Related M N p q) (e : H p u) :
    Blocked X p q ∨ ∃ v, H q v ∧ Related M N u v := by
  induction e generalizing q with
  | root =>
    cases a.view h with
    | blocked d => exact .inl d
    | app f g =>
      cases a.view f with
      | blocked d => exact .inl (d.app _ _)
      | lam k => exact .inr ⟨_,.root,k g⟩
  | left _ ih =>
    cases a.view h with
    | blocked d => exact .inl d
    | app f g =>
      rcases ih f with d|⟨_,j,k⟩
      · exact .inl (d.app _ _)
      · exact .inr ⟨_,.left j,.app k g⟩

theorem run (a : PassivePair X M N) (h : Related M N p q) (e : Hs p u) :
    Blocked X p q ∨ ∃ v, Hs q v ∧ Related M N u v := by
  induction e generalizing q with
  | refl => exact .inr ⟨_,.refl,h⟩
  | step g _ ih =>
    rcases a.step h g with d|⟨_,j,k⟩
    · exact .inl d
    rcases ih k with w|⟨_,r,f⟩
    · exact .inl (w.back g.hs j.hs)
    · exact .inr ⟨_,.step j r,f⟩

theorem can (a : PassivePair X M N) (h : Related M N p q) (e : CanLam p) :
    Blocked X p q ∨ CanLam q := by
  obtain ⟨_,d⟩ := e
  obtain ⟨_,j,_⟩ := d.head_lam
  rcases a.run h j with w|⟨_,k,g⟩
  · exact .inl w
  cases a.view g with
  | blocked r => exact .inl (r.back j k)
  | lam => exact .inr ⟨_,k.red⟩

theorem top (a : PassivePair X M N) (h : Related M N p q) (e : Top p) :
    Blocked X p q ∨ Top q := by
  obtain ⟨u,j,d⟩ := Ber.topHead.mp e
  rcases a.run h j with w|⟨v,k,g⟩
  · exact .inl w
  cases a.view g with
  | blocked r => exact .inl (r.back j k)
  | var | lam => exact .inr ⟨_,k.red,trivial⟩
  | @app f z x y r _ =>
    by_cases c : CanLam z
    · obtain ⟨l,t⟩ := (a.symm.can r.symm c).resolve_right d
      exact .inl ((Blocked.app ⟨t,l⟩ x y).back j k)
    · exact .inr ⟨_,k.red,c⟩

theorem active (a : PassivePair X M N) (h : Related M N p q) : SA X p → SA X q := by
  intro b
  obtain ⟨l,d,r⟩ := floor_iff.mp b
  clear b
  induction d generalizing q with
  | root w =>
    apply Classical.byContradiction
    intro bad
    have t : Top q := Classical.byContradiction fun n => bad ⟨_,.refl,.root (root_iff.mpr n)⟩
    have b := (a.symm.top h.symm t).resolve_right (root_iff.mp w)
    exact b.2 [] ⟨_,.refl,.root w⟩
  | push j f ih =>
    have b := (floor_iff (X := X)).mpr ⟨_,.push j f,r⟩
    rcases a.run h j with w|⟨_,k,g⟩
    · exact (w.1 [] b).elim
    apply (sa_head k).mpr
    cases a.view g with
    | blocked w => exact (w.1 [] ((sa_head j).mp b)).elim
    | app x y =>
      simp only [List.forall_mem_cons] at r
      obtain ⟨_,e,w⟩ := ih x r.2
      obtain ⟨_,s,z⟩ := (y.keep a.probe).direct.mp r.1
      exact ⟨_,e.app s,.app w z⟩

theorem equivalent (a : PassivePair X M N) : NamedEquiv (SA X) M N := by
  apply (named_equiv (.active X)).mpr
  intro C
  have scope : Scope 0 id := fun D => ⟨D,fun _ => rfl⟩
  have env : Env 0 T.var := fun _ _ => rfl
  have r : Related M N (C.fill M id) (C.fill N id) := by
    simpa only [sub_id] using Related.focus (M := M) (N := N) C scope env env Related.var
  exact ⟨a.active r,a.symm.active r.symm⟩

end PassivePair
end TLCA18.Mixed
