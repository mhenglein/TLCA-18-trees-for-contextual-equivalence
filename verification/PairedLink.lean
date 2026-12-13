import TuringContrast

/-! Matching against a fixed finite target bounds every group consulted.
Both the source of a reduction and its intermediate reducts may be larger. -/
namespace TLCA18.Paired
open Interaction T Index Labels Spectrum Oracle Finite

inductive Match (A : Pred) : T → T → Prop
  | var (i) : Match A (.var i) (.var i)
  | lam {p q} : Match A p q → Match A (.lam p) (.lam q)
  | app {p q u v} : Match A p q → Match A u v → Match A (p ⬝ u) (q ⬝ v)
  | swap {i j} : L i = L j → A (L i) → Match A (key i) (key j)

variable {A B : Pred} {p q t u v : T} {i j : Nat}

namespace Match

theorem refl (p) : Match A p p := by
  induction p with
  | var => exact .var _
  | lam _ h => exact .lam h
  | app _ _ h k => exact .app h k

theorem symm (h : Match A p q) : Match A q p := by
  induction h with
  | var => exact .var _
  | lam _ h => exact .lam h
  | app _ _ h k => exact .app h k
  | swap e d => exact .swap e.symm (e ▸ d)

theorem support (h : Match A p q)
    (d : ∀ i, i < nodes p → A i → B i) : Match B p q := by
  induction h with
  | var => exact .var _
  | lam _ ih => exact .lam (ih fun i e => d i (Nat.lt_succ_of_lt e))
  | app _ _ a b =>
    simp only [nodes] at d
    exact .app (a fun i e => d i (by omega)) (b fun i e => d i (by omega))
  | @swap i j e a =>
    refine .swap e (d _ ?_ a)
    have z := (components (L i) (R i)).1
    rw [join] at z
    simp only [key,nodes,Labels.measure]
    omega

theorem rigid (h : Match A p q) (n : Normal p) : q = p := by
  induction h with
  | var => rfl
  | lam _ ih => cases n with | lam a => rw [ih a]
  | app _ _ l r => cases n with | app _ a b => rw [l a,r b]
  | swap => exact ((loop_stack [_]).noWeak ⟨_,.refl,n.weak⟩).elim

theorem fixed (h : Match A loop q) : q = loop := by
  have a : Normal loopBody := .lam (.app (.var _) (.var _) (.var _))
  change Match _ (loopBody ⬝ loopBody) q at h
  cases h with
  | app x y => rw [x.rigid a,y.rigid a]; rfl

theorem key_inv (h : Match A (key i) q) :
    q = key i ∨ ∃ j, q = key j ∧ L i = L j ∧ A (L i) := by
  generalize z : key i = t at h
  cases h with
  | swap e d =>
    have y := congrArg Labels.index (T.app.inj z).2
    rw [readIndex,readIndex] at y
    subst_vars
    exact .inr ⟨_,rfl,e,d⟩
  | app x y =>
    obtain ⟨rfl,rfl⟩ := T.app.inj z
    exact .inl (by rw [x.fixed,y.rigid (numeralNormal i)])
  | var | lam => cases z

theorem trans (h : Match A p q) (k : Match A q t) : Match A p t := by
  induction h generalizing t with
  | var => exact k
  | lam _ ih => cases k with | lam x => exact .lam (ih x)
  | app x y l r =>
    cases k with
    | app a b => exact .app (l a) (r b)
    | @swap i j e d =>
      rw [x.symm.fixed,y.symm.rigid (numeralNormal i)]
      exact .swap e d
  | swap e d =>
    rcases k.key_inv with rfl | ⟨_,rfl,g,_⟩
    · exact .swap e d
    · exact .swap (e.trans g) d

theorem ren (h : Match A p q) (f) : Match A (p.ren f) (q.ren f) := by
  induction h generalizing f with
  | var => exact .var _
  | lam _ ih => exact .lam (ih _)
  | app _ _ l r => exact .app (l _) (r _)
  | @swap i j e d => rw [(closedKey i).ren,(closedKey j).ren]; exact .swap e d

theorem sub (h : Match A p q) {s r : Nat → T} (m : ∀ i, Match A (s i) (r i)) :
    Match A (p.sub s) (q.sub r) := by
  induction h generalizing s r with
  | var => exact m _
  | lam _ ih =>
    apply Match.lam
    apply ih
    rintro (_|i)
    · exact .var _
    · exact (m i).ren _
  | app _ _ l k => exact .app (l m) (k m)
  | @swap i j e d => rw [(closedKey i).sub,(closedKey j).sub]; exact .swap e d

theorem fill (h : Match A p q) (C : Context) (σ) : Match A (C.fill p σ) (C.fill q σ) := by
  induction C generalizing σ with
  | hole => exact h.ren _
  | bind _ _ ih => exact .lam (ih _)
  | left _ _ ih => exact .app (ih _) (.refl _)
  | right _ _ ih => exact .app (.refl _) (ih _)

theorem step (h : Match A p q) (r : Par p u) : ∃ v, Par q v ∧ Match A u v := by
  induction h generalizing u with
  | var => exact ⟨_,r,by cases r; exact .var _⟩
  | lam _ ih =>
    cases r with
    | lam d => obtain ⟨_,a,b⟩ := ih d; exact ⟨_,.lam a,.lam b⟩
  | app f _ l k =>
    cases r with
    | app a b =>
      obtain ⟨_,c,x⟩ := l a
      obtain ⟨_,d,y⟩ := k b
      exact ⟨_,.app c d,.app x y⟩
    | beta a b =>
      obtain ⟨_,c,x⟩ := l (.lam a)
      obtain ⟨_,d,y⟩ := k b
      cases f
      cases c with
      | lam z =>
        cases x with
        | lam w =>
          refine ⟨_,.beta z d,w.sub ?_⟩
          rintro (_|i)
          · exact y
          · exact .var _
  | swap e a =>
    rw [keyFixed r.red]
    exact ⟨_,.refl _,.swap e a⟩

theorem red (h : Match A p q) (r : Red p u) : ∃ v, Red q v ∧ Match A u v := by
  induction r generalizing q with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,b,d⟩ := h.step a
    obtain ⟨_,k,e⟩ := ih d
    exact ⟨_,.step b k,e⟩

theorem root (h : Match A p q) (d : Root p) : Root q := by
  intro t r
  obtain ⟨_,e,g⟩ := h.symm.red r
  obtain ⟨_,_,k⟩ := d _ e
  obtain ⟨_,f,w⟩ := g.symm.red k
  cases w with
  | app a _ => cases a; exact ⟨_,_,f⟩

end Match
end TLCA18.Paired
