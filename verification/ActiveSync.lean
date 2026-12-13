import ActiveMachine

/-! Extend the simulation to positive tests on a finite permanent
argument list. Normal targets are preserved, even when open. -/
namespace TLCA18.Ber
open Interaction T Index Realizer

variable {O X : T → Prop} {p q r t : T}

theorem atomDark (c : p.Closed) (h : ¬ CanLam p) : ¬ Weak p := by
  have free {u : T} (a : Neutral u) : ¬ u.Closed := by
    induction a with
    | var => exact Nat.not_lt_zero _
    | app _ ih => exact fun z => ih z.1
  rintro ⟨_,e,a|⟨_,rfl⟩⟩
  · exact free a (e.closed c)
  · exact h ⟨_,e⟩

/-- Below a permanent application, expose corresponding subterms or
use the cell observation directly. A cell has no weak head form. -/
theorem Sync.parts (s : Stable O) (h : Sync O (p ⬝ q) t) (no : ¬ CanLam p) :
    (¬ Weak (p ⬝ q)) ∧ (O (p ⬝ q) ↔ O t) ∨
    ∃ u v, Hs t (u ⬝ v) ∧ Sync O p u ∧ Sync O q v := by
  generalize e : p ⬝ q = w at h
  induction h generalizing p q with
  | var | lam => cases e
  | app a b => cases e; exact .inr ⟨_,_,.refl,a,b⟩
  | atom k => exact .inl ⟨atomDark k.lc k.left,k.obs⟩
  | delay a b _ ih =>
    rw [← e] at a
    obtain ⟨u,rfl,d⟩ := a.app_inv no
    rcases ih (p := u) (q := q) (fun x => no (CanLam.back d.red x)) rfl with
      ⟨z,g⟩|⟨_,_,l,x,y⟩
    · refine .inl ⟨?_,?_⟩
      · rw [← e]; exact fun w => z ((weak_red a.red).mp w)
      · rw [← e]; exact (s a).trans (g.trans (s b).symm)
    · exact .inr ⟨_,_,b.trans l,.delay d .refl x,y⟩
  | tape a _ _ i =>
    have r := a.step i
    rw [← e] at r
    exact (app_not_lam no ⟨_,r.red⟩).elim

theorem Sync.normal (s : Stable O) (h : Sync O p q) (n : Normal t) (r : Red p t) :
    Red q t := by
  induction n generalizing p q with
  | var i =>
    have z := h.steps s r.head_var
    generalize e : T.var i = u at z
    clear r h
    induction z with
    | var => cases e; exact .refl
    | lam | app => cases e
    | atom k => exact (atomDark k.lc k.left ⟨_,.refl,.inl (e ▸ Neutral.var i)⟩).elim
    | delay a b _ ih =>
      subst_vars
      cases a with
      | refl => exact b.red.trans (ih rfl)
      | step g _ => cases g
    | tape a _ _ i =>
      obtain ⟨_,_,d⟩ := a.app i
      cases e.trans d
  | lam _ ih =>
    obtain ⟨_,d,g⟩ := r.head_lam
    obtain ⟨_,l,k⟩ := (h.steps s d).expose
    exact l.red.trans (ih k g).lam
  | app a _ _ x y =>
    obtain ⟨_,d,k⟩ := r.factor
    cases k with
    | app u v =>
      rcases (h.steps s d).parts s (fun w => a.noLam (CanLam.forward u.red w)) with
        ⟨z,_⟩|⟨_,_,l,g,f⟩
      · exact (z ⟨_,u.red.app v,.inl (.app a)⟩).elim
      · exact l.red.trans ((x g u.red).app (y f v))

def Preserved (X : T → Prop) :=
  ∀ {p q}, Sync (SA X) p q → Reaches X p → Reaches X q

theorem allPreserved : Preserved AnyArg := fun _ _ => ⟨_,.refl,trivial⟩

theorem normalPreserved (x : ∀ t, X t → Normal t) : Preserved X := by
  rintro p q h ⟨t,d,r⟩
  exact ⟨_,h.normal (fun e => sa_head e) (x t r) d,r⟩

theorem Sync.active (x : Preserved X) (h : Sync (SA X) p q) : SA X p → SA X q := by
  intro a
  obtain ⟨l,f,r⟩ := floor_iff.mp a
  clear a
  have s : Stable (SA X) := fun e => sa_head e
  induction f generalizing q with
  | root g => exact ⟨_,.refl,.root (root_iff.mpr (fun t => root_iff.mp g ((h.top s).mpr t)))⟩
  | push e k ih =>
    rcases (h.steps s e).parts s k.noLam with ⟨_,z⟩|⟨_,_,d,u,v⟩
    · exact z.mp (floor_iff.mpr ⟨_,.push .refl k,r⟩)
    · simp only [List.forall_mem_cons] at r
      obtain ⟨_,b,g⟩ := ih u r.2
      obtain ⟨_,j,y⟩ := x v r.1
      exact ⟨_,d.red.trans (b.app j),.app g y⟩

theorem Sync.head (h : Sync (SA AnyArg) p q) : HA p → HA q := by
  rintro ⟨_,e,g⟩
  induction g generalizing p q with
  | base a =>
    obtain ⟨_,r,k⟩ := h.active allPreserved ⟨_,e,a⟩
    exact ⟨_,r,.base k⟩
  | lam _ ih =>
    obtain ⟨_,d,k⟩ := e.head_lam
    obtain ⟨_,b,c⟩ := (h.steps (fun z => sa_head z) d).expose
    exact (ha_red b.red).mpr (ha_lam.mpr (ih c k))

end TLCA18.Ber
