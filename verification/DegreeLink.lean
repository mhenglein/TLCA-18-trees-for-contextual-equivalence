import DegreePath

/-! Follow all residuals of one replacement. A marked term may reduce
internally but cannot become a function at the boundary. -/
namespace TLCA18.Degree
open Interaction T Index Ber

inductive Link (m : Bank) (i j : Nat) : T → T → Prop
  | var (k) : Link m i j (.var k) (.var k)
  | lam {p q} : Link m i j p q → Link m i j (.lam p) (.lam q)
  | app {p q u v} : Link m i j p q → Link m i j u v → Link m i j (p ⬝ u) (q ⬝ v)
  | mark {p q} : Red (m.term i) p → Red (m.term j) q → Link m i j p q

variable {m : Bank} {i j : Nat} {p q r t u v : T}

theorem blind (d : Red (m.term i) p) : ¬ CanLam p :=
  fun h => m.dark i (CanLam.back d h)

theorem invisible (d : Red (m.term i) p) : ¬ Weak p :=
  atomDark (d.closed (m.closed i)) (blind d)

theorem never (d : Red (m.term i) (.lam p)) : False := m.dark i ⟨_,d⟩

namespace Link

theorem refl (p) : Link m i j p p := by
  induction p with
  | var => exact .var _
  | lam _ h => exact .lam h
  | app _ _ h k => exact .app h k

theorem symm (h : Link m i j p q) : Link m j i q p := by
  induction h with
  | var => exact .var _
  | lam _ x => exact .lam x
  | app _ _ l r => exact .app l r
  | mark d e => exact .mark e d

theorem connected (h : Link m i j p q) : D m p q := by
  induction h with
  | var => exact .refl _
  | lam _ x => exact x.lam
  | app _ _ x y => exact x.app y
  | mark d e => exact (D.beta d).2.trans ((D.tag m i j []).trans (D.beta e).1)

theorem ren (h : Link m i j p q) (f) : Link m i j (p.ren f) (q.ren f) := by
  induction h generalizing f with
  | var => exact .var _
  | lam _ ih => exact .lam (ih _)
  | app _ _ l r => exact .app (l _) (r _)
  | mark d e =>
    rw [(d.closed (m.closed i)).ren,(e.closed (m.closed j)).ren]
    exact .mark d e

theorem sub (h : Link m i j p q) {s r : Nat → T} (e : ∀ k, Link m i j (s k) (r k)) :
    Link m i j (p.sub s) (q.sub r) := by
  induction h generalizing s r with
  | var => exact e _
  | lam _ ih =>
    apply Link.lam
    apply ih
    rintro (_|k)
    · exact .var 0
    · exact (e k).ren _
  | app _ _ x y => exact .app (x e) (y e)
  | mark d g =>
    rw [(d.closed (m.closed i)).sub,(g.closed (m.closed j)).sub]
    exact .mark d g

theorem fill (h : Link m i j p q) (C : Context) (σ) :
    Link m i j (C.fill p σ) (C.fill q σ) := by
  induction C generalizing σ with
  | hole => exact h.ren σ
  | bind _ _ ih => exact .lam (ih _)
  | left _ _ ih => exact .app (ih _) (.refl _)
  | right _ _ ih => exact .app (.refl _) (ih _)

theorem wrap (h : Link m i j p q) (l : Frames) : Link m i j (lit l p) (lit l q) := by
  induction l with
  | nil => exact h
  | cons k l ih =>
    change Link _ _ _ (Ber.frame k (lit l p)) (Ber.frame k (lit l q))
    unfold Ber.frame
    split
    · exact .app ih (.refl _)
    split
    · exact .app (.refl _) ih
    exact .lam ih

theorem step (h : Link m i j p q) (r : Par p u) : ∃ v, Par q v ∧ Link m i j u v := by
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
      cases f with
      | mark e => exact (never e).elim
      | lam =>
        cases c with
        | lam z =>
          cases x with
          | mark e => exact (never e).elim
          | lam w =>
            refine ⟨_,.beta z d,w.sub ?_⟩
            rintro (_|k)
            · exact y
            · exact .var _
  | mark a b => exact ⟨_,.refl _,.mark (a.trans r.red) b⟩

theorem red (h : Link m i j p q) (r : Red p u) : ∃ v, Red q v ∧ Link m i j u v := by
  induction r generalizing q with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,b,d⟩ := h.step a
    obtain ⟨_,k,e⟩ := ih d
    exact ⟨_,.step b k,e⟩

theorem can (h : Link m i j p q) : CanLam p → CanLam q := by
  rintro ⟨_,d⟩
  obtain ⟨_,r,t⟩ := h.red d
  cases t with
  | lam => exact ⟨_,r⟩
  | mark e => exact (never e).elim

theorem parts (h : Link m i j (p ⬝ q) t) (w : Weak (p ⬝ q)) :
    ∃ u v, t = u ⬝ v ∧ Link m i j p u ∧ Link m i j q v := by
  cases h with
  | app x y => exact ⟨_,_,rfl,x,y⟩
  | mark d => exact (invisible d w).elim

theorem rigid (h : Link m i j p q) (n : Normal p) : q = p := by
  induction h with
  | var => rfl
  | lam _ ih => cases n with | lam x => rw [ih x]
  | app _ _ l r => cases n with | app _ x y => rw [l x,r y]
  | mark d => exact (invisible d ⟨_,.refl,n.weak⟩).elim

theorem clock {k} (h : Link m i j (Complexity.clock k) q) : q = Complexity.clock k := by
  induction k generalizing q with
  | zero =>
    change Link _ _ _ (beastBody ⬝ beastBody) q at h
    have n : Normal beastBody := .lam (.lam (.app (.var _) (.var _) (.var _)))
    obtain ⟨_,_,rfl,l,r⟩ := h.parts ⟨_,unfold_beast.red,.inr ⟨_,rfl⟩⟩
    rw [l.rigid n,r.rigid n]; rfl
  | succ k ih =>
    change Link _ _ _ (.lam (Complexity.clock k)) q at h
    cases h with
    | mark e => exact (never e).elim
    | lam g => exact congrArg T.lam (ih g)

end Link
end TLCA18.Degree
