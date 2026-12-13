import Interaction

/-! One reduction simulation for both arbitrary large tags and the
    independent reducts of two fixed inputs. Each side has a side condition
    and a set of payloads. Safety is needed only for the transport lemmas. -/
namespace TLCA18.Simulation
open Interaction T

variable {p q u v t : T}

theorem fixedLoop (e : Par loop t) : t = loop := by
  have body {s} (d : Par (.var 0 ⬝ .var 0) s) : s = .var 0 ⬝ .var 0 := by
    cases d with | app a b => cases a; cases b; rfl
  have delta {s} (d : Par loopBody s) : s = loopBody := by
    cases d with | lam a => rw [body a]; rfl
  cases e with
  | app a b => rw [delta a,delta b]; rfl
  | beta a b => rw [body a,delta b]; rfl

theorem fixedRed (e : Red loop t) : t = loop := by
  generalize eq : loop = a at e ⊢
  induction e with
  | refl => rfl
  | step h _ ih => subst_vars; cases fixedLoop h; exact ih rfl

theorem unguard (d : Red (loop ⬝ u) t) : ∃ z, t = loop ⬝ z ∧ Red u z := by
  obtain ⟨_,z,rfl,g,k⟩ := d.app_inv loop_root.noLam
  exact ⟨z,by rw [fixedRed g],k⟩

structure Safe (a : Prop) (P : T → Prop) : Prop where
  closed : a → ∀ {p}, P p → p.Closed
  step : ∀ {p q}, P p → Par p q → P q

inductive Link (a b : Prop) (P Q : T → Prop) : T → T → Prop
  | var (i) : Link a b P Q (.var i) (.var i)
  | lam {p q : T} : Link a b P Q p q → Link a b P Q (.lam p) (.lam q)
  | app {p q u v : T} : Link a b P Q p q → Link a b P Q u v → Link a b P Q (p ⬝ u) (q ⬝ v)
  | mark {u v : T} : a → b → P u → Q v → Link a b P Q (loop ⬝ u) (loop ⬝ v)

variable {a b : Prop} {P Q : T → Prop}

theorem Link.refl (p : T) : Link a b P Q p p := by
  induction p with
  | var => exact .var _
  | lam _ x => exact .lam x
  | app _ _ x y => exact .app x y

theorem Link.symm (h : Link a b P Q p q) : Link b a Q P q p := by
  induction h with
  | var => exact .var _
  | lam _ x => exact .lam x
  | app _ _ x y => exact .app x y
  | mark a b r t => exact .mark b a t r

theorem Link.ren (sx : Safe a P) (sy : Safe b Q) (h : Link a b P Q p q) (f) : Link a b P Q (p.ren f) (q.ren f) := by
  induction h generalizing f with
  | var => exact .var _
  | lam _ x => exact .lam (x _)
  | app _ _ x y => exact .app (x _) (y _)
  | mark a b r t =>
    rw [(loop_closed.app (sx.closed a r)).ren,(loop_closed.app (sy.closed b t)).ren]
    exact .mark a b r t

theorem Link.sub (sx : Safe a P) (sy : Safe b Q) (h : Link a b P Q p q) {s r : Nat → T} (e : ∀ i, Link a b P Q (s i) (r i)) :
    Link a b P Q (p.sub s) (q.sub r) := by
  induction h generalizing s r with
  | var => exact e _
  | lam _ ih =>
    apply Link.lam
    apply ih
    intro i
    cases i with
    | zero => exact .var 0
    | succ i => exact (e i).ren sx sy _
  | app _ _ x y => exact .app (x e) (y e)
  | mark a b d t =>
    rw [(loop_closed.app (sx.closed a d)).sub,(loop_closed.app (sy.closed b t)).sub]
    exact .mark a b d t

theorem Link.fill (sx : Safe a P) (sy : Safe b Q) (h : Link a b P Q p q) (C : Context) (σ) :
    Link a b P Q (C.fill p σ) (C.fill q σ) := by
  induction C generalizing σ with
  | hole => exact h.ren sx sy _
  | bind _ _ ih => exact .lam (ih _)
  | left _ _ ih => exact .app (ih _) (.refl _)
  | right _ _ ih => exact .app (.refl _) (ih _)

theorem Link.step (sx : Safe a P) (sy : Safe b Q) (h : Link a b P Q p q) (r : Par p u) : ∃ v, Par q v ∧ Link a b P Q u v := by
  induction h generalizing u with
  | var => exact ⟨_,r,by cases r; exact .var _⟩
  | lam _ ih =>
    cases r with
    | lam d =>
      obtain ⟨_,a,b⟩ := ih d
      exact ⟨_,.lam a,.lam b⟩
  | app f _ left right =>
    cases r with
    | app a b =>
      obtain ⟨_,c,x⟩ := left a
      obtain ⟨_,d,y⟩ := right b
      exact ⟨_,.app c d,.app x y⟩
    | beta a b =>
      obtain ⟨_,c,x⟩ := left (.lam a)
      obtain ⟨_,d,y⟩ := right b
      cases f
      cases c with
      | lam z =>
        cases x with
        | lam w =>
          refine ⟨_,.beta z d,w.sub sx sy ?_⟩
          intro k
          cases k with
          | zero => exact y
          | succ => exact .var _
  | mark a b d t =>
    cases r with
    | app g e =>
      rw [fixedLoop g]
      exact ⟨_,.refl _,.mark a b (sx.step d e) t⟩

theorem Link.red (sx : Safe a P) (sy : Safe b Q) (h : Link a b P Q p q) (r : Red p u) : ∃ v, Red q v ∧ Link a b P Q u v := by
  induction r generalizing q with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,b,d⟩ := h.step sx sy a
    obtain ⟨_,k,e⟩ := ih d
    exact ⟨_,.step b k,e⟩

/-- The universal quantifier over reducts needs matching in both directions. -/
theorem Link.root (sx : Safe a P) (sy : Safe b Q) (h : Link a b P Q p q) (d : Root p) : Root q := by
  intro t r
  obtain ⟨_,e,g⟩ := h.symm.red sy sx r
  obtain ⟨_,_,k⟩ := d _ e
  obtain ⟨_,f,w⟩ := g.symm.red sx sy k
  cases w with
  | app a _ => cases a; exact ⟨_,_,f⟩

end TLCA18.Simulation
