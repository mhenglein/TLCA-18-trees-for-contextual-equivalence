import SeriesData

/-! A permanent positive numeral cannot occur on the spine of an active-row
machine, even when there is no finite floor. -/
namespace TLCA18.Tagged
open Interaction T Ber Realizer Degree

inductive Marker : Nat → T → Prop
  | tag {p} (n : Nat) : ¬ CanLam p → Marker 0 (p ⬝ Labels.numeral (n+1))
  | push {k p q} : Marker k p → Marker (k+1) (p ⬝ q)

def Clean (t : T) := ∀ ⦃k u⦄, Red t u → ¬ Marker k u

variable {p q t : T} {k : Nat}

theorem nonzero {n : Nat} (e : Interaction.ident = Labels.numeral (n+1)) : False := by
  have a : Labels.numeral 0 = Labels.numeral (n+1) := e
  have := congrArg Labels.index a
  simp only [Labels.readIndex] at this
  contradiction

theorem Marker.noLam (h : Marker k t) : ¬ CanLam t := by
  induction h with
  | tag n d => exact app_not_lam d
  | push _ ih => exact app_not_lam ih

theorem Marker.advance (h : Marker k p) (e : Red p q) : Marker k q := by
  induction h generalizing q with
  | tag n d =>
    obtain ⟨_,_,rfl,f,g⟩ := e.app_inv d
    rw [(Labels.numeralNormal _).rigid g]
    exact .tag n (fun w => d (CanLam.back f w))
  | push h ih =>
    obtain ⟨_,_,rfl,f,_⟩ := e.app_inv h.noLam
    exact .push (ih f)

theorem Clean.back (d : Red p q) (a : Clean q) : Clean p := by
  intro k u r m
  obtain ⟨_,s,t⟩ := d.join r
  exact a s (m.advance t)

theorem Clean.next (a : Clean p) (d : Red p q) : Clean q :=
  fun {_ _} r => a (d.trans r)

theorem rootClean (h : Root p) : Clean p := by
  intro k u r m
  have v := root_iff.mp ((root_red r).mp h)
  cases m with
  | tag n d => exact v ⟨_,.refl,d⟩
  | push w => exact v ⟨_,.refl,w.noLam⟩

theorem stackClean (h : ¬ CanLam p) (g : Clean p) (n) : Clean (stack p n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    intro k u r m
    obtain ⟨_,_,rfl,f,d⟩ := r.app_inv (stackNo h n)
    cases m with
    | tag => exact nonzero ((show Normal Interaction.ident from .lam (.var 0)).rigid d).symm
    | push a => exact ih f a

theorem tooDeep (d : ¬ CanLam p) (n) (r : Red (stack p (n+1)) q) :
    ¬ Marker n q := by
  induction n generalizing q with
  | zero =>
    obtain ⟨_,_,rfl,_,e⟩ := r.app_inv d
    intro m
    cases m with
    | tag => exact nonzero ((show Normal Interaction.ident from .lam (.var 0)).rigid e).symm
  | succ n ih =>
    obtain ⟨_,_,rfl,f,_⟩ := r.app_inv (stackNo d (n+1))
    intro m
    cases m with
    | push a => exact ih f a

theorem cleanRun {p : Nat → T} {d : Nat → Nat} (h : Moves p d) :
    Clean (stack (p 0) (d 0)) := by
  have split (b m) (hb : b ≤ d m) : stack (p m) (d m) = stack (residual p d b m) b := by
    unfold residual
    rw [← stackAdd,Nat.sub_add_cancel hb]
  by_cases g : Low d
  · obtain ⟨b,r,m,a⟩ := leastReturn g
    apply Clean.back (h.whole m).red
    rw [split _ _ (a m (Nat.le_refl _))]
    exact stackClean (h.noLam a) (rootClean (h.root a r)) _
  intro k u r l
  obtain ⟨m,a⟩ := noLow (d := d) (k+1) (fun i _ v => g ⟨i,v⟩)
  have b := (h.whole m).red
  rw [split _ _ (a m (Nat.le_refl _))] at b
  obtain ⟨_,s,t⟩ := b.join r
  exact tooDeep (h.noLam a) _ s (l.advance t)

theorem cleanRow {F : Matrix₄} {f g s : T} (a : f.Closed) (b : g.Closed) (c : s.Closed)
    (u : holds Nat.succ s)
    (m : holds (fun e i => down (depth (F e i))) f)
    (r : holds (fun e i => rise (depth (F e i))) g) (e i) :
    Clean (build f g s e ⬝ tick s i) := by
  obtain ⟨v,w⟩ := ticks c u i
  have y := Coding.churchClosed e
  have run := moving (d := depth (F e i)) (a.app y) (b.app y) c v u
    (m y (numeral e) v w) (r y (numeral e) v w)
  have eq : depth (F e i) 0 = 1 := by unfold depth; split <;> rfl
  have z := cleanRun run
  rw [eq] at z
  exact Clean.back (startStep (a.app y) (b.app y) c _).red z

end TLCA18.Tagged
