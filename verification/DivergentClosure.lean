import DivergentTests

/-! Paired closures. Environments may differ when a computation copies
a suspended argument. Only weak head contractions are used to open them. -/
namespace TLCA18.Divergent
open Interaction T

inductive Related (M N : T) : T → T → Prop where
  | var (i : Nat) : Related M N (.var i) (.var i)
  | app {p q u v} : Related M N p q → Related M N u v → Related M N (p ⬝ u) (q ⬝ v)
  | shared (p : T) {s t} : (∀ i, Related M N (s i) (t i)) →
      Related M N (p.sub s) (p.sub t)
  | focus (C : Context) {k ρ s t} : Scope k ρ → Env k s → Env k t →
      (∀ i, Related M N (s i) (t i)) →
      Related M N ((C.fill M ρ).sub s) ((C.fill N ρ).sub t)

structure Tests (X : T → Prop) (M N : T) : Prop where
  left : ¬ Weak M
  right : ¬ Weak N
  probe : Probe X M N
  profile : Profile X M N

def Done (X : T → Prop) (p q : T) :=
  ¬ CanLam p ∧ ¬ CanLam q ∧ (SA X p ↔ SA X q)

inductive View (X : T → Prop) (M N : T) : T → T → Prop where
  | done {p q} : Done X p q → View X M N p q
  | var (i : Nat) : View X M N (.var i) (.var i)
  | app {p q u v} : Related M N p q → Related M N u v → View X M N (p ⬝ u) (q ⬝ v)
  | lam {p q : T} : (∀ {u v}, Related M N u v → Related M N (p.inst u) (q.inst v)) →
      View X M N (.lam p) (.lam q)

variable {p q u v M N : T} {X : T → Prop} {s t : Nat → T}

theorem Tests.symm (h : Tests X M N) : Tests X N M :=
  ⟨h.right,h.left,fun C _ _ d e => (h.probe C _ _ e d).symm,fun s => (h.profile s).symm⟩

theorem Related.symm (h : Related M N p q) : Related N M q p := by
  induction h with
  | var i => exact .var i
  | app _ _ a b => exact .app a b
  | shared p _ ih => exact .shared p ih
  | focus C a b c _ ih => exact .focus C a c b ih

theorem Related.keep (h : Related M N p q) (a : Probe X M N) : Keep X p q := by
  induction h with
  | var => exact fun _ => Iff.rfl
  | app _ _ f g => exact f.app g
  | shared p _ ih => exact keepSub ih p
  | @focus C k ρ s t d b _ _ ih =>
    intro z
    exact (a.keep C d b z).trans (keepSub ih (C.fill N ρ) z)

theorem closeBody (p u : T) (s) : (p.sub (up s)).inst u = p.sub (ext u s) := by
  unfold inst
  rw [sub_sub]
  apply congrArg (fun f => p.sub f)
  funext i
  cases i with
  | zero => rfl
  | succ i => exact inst_ren_succ _ _

theorem Tests.hole (a : Tests X M N) (d : ∀ i, Related M N (s i) (t i)) :
    Done X (M.sub s) (N.sub t) := by
  refine ⟨neverLam a.left s,neverLam a.right t,(a.profile s).trans ?_⟩
  rw [onSomeList a.right,onSomeList a.right]
  apply exists_congr
  intro l
  apply and_congr_right
  intro _
  apply forall_congr'
  intro z
  exact forall_congr' (fun _ => exchange (fun i => (d i).keep a.probe) z)

theorem Related.view (h : Related M N p q) (a : Tests X M N) : View X M N p q := by
  induction h with
  | var i => exact .var i
  | app f g => exact .app f g
  | @shared p s t r ih =>
    cases p with
    | var i => exact ih i
    | app p q => exact .app (.shared p r) (.shared q r)
    | lam b =>
      apply View.lam
      intro u v k
      rw [closeBody,closeBody]
      exact .shared b (by rintro (_|i); exact k; exact r i)
  | @focus C k ρ s t d b c r _ =>
    cases C with
    | hole =>
      rw [Context.fill,Context.fill,sub_ren,sub_ren]
      exact .done (a.hole (fun i => r (ρ i)))
    | left C z => exact .app (.focus C d b c r) (.shared z r)
    | right z C => exact .app (.shared z r) (.focus C d b c r)
    | bind x C =>
      apply View.lam
      intro u v j
      rw [closeBody,closeBody]
      exact .focus C (d.bind x) (b.extend u) (c.extend v)
        (by rintro (_|i); exact j; exact r i)

theorem permanent (h : ¬ CanLam p) : SA X (p ⬝ q) ↔ SA X p ∧ Reaches X q := by
  constructor
  · rintro ⟨_,e,y⟩
    obtain ⟨u,v,rfl,k,d⟩ := e.app_inv h
    cases y with
    | root g => exact (root_iff.mp g ⟨_,.refl,fun c => h (CanLam.back k c)⟩).elim
    | app a b => exact ⟨⟨_,k,a⟩,_,d,b⟩
  · rintro ⟨⟨_,k,a⟩,_,d,b⟩
    exact ⟨_,k.app d,.app a b⟩

theorem Done.app (h : Done X p q) (d : Keep X u v) : Done X (p ⬝ u) (q ⬝ v) :=
  ⟨app_not_lam h.1,app_not_lam h.2.1,(permanent h.1).trans
    ((and_congr h.2.2 d.direct).trans (permanent h.2.1).symm)⟩

theorem Related.step (a : Tests X M N) (h : Related M N p q) (e : H p u) :
    Done X p q ∨ ∃ v, H q v ∧ Related M N u v := by
  induction e generalizing q with
  | root =>
    cases h.view a with
    | done d => exact .inl d
    | app f g =>
      cases f.view a with
      | done d => exact (d.1 ⟨_,.refl⟩).elim
      | lam k => exact .inr ⟨_,.root,k g⟩
  | left _ ih =>
    cases h.view a with
    | done d => exact .inl d
    | app f g =>
      rcases ih f with d|⟨_,j,k⟩
      · exact .inl (d.app (g.keep a.probe))
      · exact .inr ⟨_,.left j,.app k g⟩

theorem Related.run (a : Tests X M N) (h : Related M N p q) (e : Hs p u) :
    Done X p q ∨ ∃ v, Hs q v ∧ Related M N u v := by
  induction e generalizing q with
  | refl => exact .inr ⟨_,.refl,h⟩
  | step g _ ih =>
    rcases h.step a g with d|⟨_,j,k⟩
    · exact .inl d
    rcases ih k with w|⟨_,r,f⟩
    · exact .inl ⟨fun c => w.1 (CanLam.forward g.red c),
        fun c => w.2.1 (CanLam.forward j.red c),
        (sa_head g.hs).trans (w.2.2.trans (sa_head j.hs).symm)⟩
    · exact .inr ⟨_,.step j r,f⟩

end TLCA18.Divergent
