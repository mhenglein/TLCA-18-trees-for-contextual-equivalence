import SeriesTapes

/-! A tape may be reduced at arbitrary positions. If a reduct is
an abstraction, factor its derivation through the unique weak head
abstraction. Only the two children of its neutral body can change. -/
namespace TLCA18.Series
open Interaction T Index Ber Degree Realizer

variable {p q u v r t : T}

theorem headUnique (h : Hs p (.lam u)) (d : Hs p (.lam v)) : u = v := by
  generalize e : T.lam u = w at h
  induction h with
  | refl =>
    cases e
    cases d with
    | refl => rfl
    | step a => cases a
  | step a _ ih =>
    cases d with
    | refl => cases a
    | step b c => cases a.det b; exact ih c e

theorem tapeBody {A B : Nat → T} (h : Tape A B) {k} (d : Red (A k) (.lam p)) :
    ∃ x y, p = .var 0 ⬝ x ⬝ y ∧ Red (B k) x ∧ Red (A (k+1)) y := by
  obtain ⟨a,s,b⟩ := d.head_lam
  have eq : a = .var 0 ⬝ B k ⬝ A (k+1) := headUnique s (h.step k)
  rw [eq] at b
  obtain ⟨_,y,rfl,l,r⟩ := b.app_inv (Neutral.app (Neutral.var _)).noLam
  obtain ⟨x,rfl,e⟩ := l.var_app_inv
  exact ⟨x,y,rfl,e,r⟩

/-- Data for an exchange between two agreeing tapes. The path
relation is unrestricted even on the tails. -/
structure Twin (w : System) where
  A : Nat → T
  B : Nat → T
  C : Nat → T
  D : Nat → T
  left : Tape A B
  right : Tape C D
  cells : ∀ n, Cell (AnswerX w) (B n) (D n)
  linkC : ∀ n, Route w allow (B n) (D n)
  linkT : ∀ n, Route w allow (A n) (C n)

variable {w : System}

def Twin.flip (b : Twin w) : Twin w :=
  ⟨b.C,b.D,b.A,b.B,b.right,b.left,fun n => (b.cells n).symm,
    fun n => (b.linkC n).symm,fun n => (b.linkT n).symm⟩

inductive Mirror (b : Twin w) : T → T → Prop
  | var (i) : Mirror b (.var i) (.var i)
  | lam {p q : T} : Mirror b p q → Mirror b (.lam p) (.lam q)
  | app {p q u v : T} : Mirror b p q → Mirror b u v → Mirror b (p ⬝ u) (q ⬝ v)
  | cell (n : Nat) {p q : T} : Red (b.B n) p → Red (b.D n) q → Mirror b p q
  | tape (n : Nat) {p q : T} : Red (b.A n) p → Red (b.C n) q → Mirror b p q

namespace Mirror
variable {b : Twin w}

theorem refl (p : T) : Mirror b p p := by
  induction p with
  | var => exact .var _
  | lam _ h => exact .lam h
  | app _ _ h k => exact .app h k

theorem symm (h : Mirror b p q) : Mirror b.flip q p := by
  induction h with
  | var => exact .var _
  | lam _ x => exact .lam x
  | app _ _ x y => exact .app x y
  | cell n d e => exact .cell n e d
  | tape n d e => exact .tape n e d

theorem connected (h : Mirror b p q) : Route w allow p q := by
  induction h with
  | var => exact .refl _
  | lam _ x => exact x.lam
  | app _ _ x y => exact x.app y
  | cell n d e => exact (Route.beta d).2.trans ((b.linkC n).trans (Route.beta e).1)
  | tape n d e => exact (Route.beta d).2.trans ((b.linkT n).trans (Route.beta e).1)

theorem ren (h : Mirror b p q) (f) : Mirror b (p.ren f) (q.ren f) := by
  induction h generalizing f with
  | var => exact .var _
  | lam _ ih => exact .lam (ih _)
  | app _ _ l r => exact .app (l _) (r _)
  | cell n d e =>
    rw [(d.closed (b.cells n).lc).ren,(e.closed (b.cells n).rc).ren]
    exact .cell n d e
  | tape n d e =>
    rw [(d.closed (b.left.closed n)).ren,(e.closed (b.right.closed n)).ren]
    exact .tape n d e

theorem sub (h : Mirror b p q) {s r : Nat → T} (e : ∀ k, Mirror b (s k) (r k)) :
    Mirror b (p.sub s) (q.sub r) := by
  induction h generalizing s r with
  | var => exact e _
  | lam _ ih =>
    apply Mirror.lam
    apply ih
    rintro (_|k)
    · exact .var 0
    · exact (e k).ren _
  | app _ _ x y => exact .app (x e) (y e)
  | cell n d g =>
    rw [(d.closed (b.cells n).lc).sub,(g.closed (b.cells n).rc).sub]
    exact .cell n d g
  | tape n d g =>
    rw [(d.closed (b.left.closed n)).sub,(g.closed (b.right.closed n)).sub]
    exact .tape n d g

theorem fill (h : Mirror b p q) (C : Context) (σ) :
    Mirror b (C.fill p σ) (C.fill q σ) := by
  induction C generalizing σ with
  | hole => exact h.ren σ
  | bind _ _ ih => exact .lam (ih _)
  | left _ _ ih => exact .app (ih _) (.refl _)
  | right _ _ ih => exact .app (.refl _) (ih _)

theorem expose (h : Mirror b (.lam p) q) : ∃ u, Red q (.lam u) ∧ Mirror b p u := by
  cases h with
  | lam a => exact ⟨_,.refl,a⟩
  | cell n d => exact ((b.cells n).left ⟨_,d⟩).elim
  | tape n d e =>
    obtain ⟨x,y,rfl,k,l⟩ := tapeBody b.left d
    obtain ⟨_,g,r⟩ := e.join (b.right.step n).red
    obtain ⟨u,rfl,_⟩ := r.lam_inv
    obtain ⟨a,c,rfl,j,t⟩ := tapeBody b.right (e.trans g)
    exact ⟨_,g,.app (.app (.var 0) (.cell n k j)) (.tape (n+1) l t)⟩

theorem step (h : Mirror b p q) (d : Par p u) : ∃ v, Red q v ∧ Mirror b u v := by
  induction h generalizing u with
  | var => exact ⟨_,d.red,by cases d; exact .var _⟩
  | lam _ ih =>
    cases d with
    | lam e =>
      obtain ⟨_,r,k⟩ := ih e
      exact ⟨_,r.lam,.lam k⟩
  | app _ _ left right =>
    cases d with
    | app a c =>
      obtain ⟨_,f,x⟩ := left a
      obtain ⟨_,g,y⟩ := right c
      exact ⟨_,f.app g,.app x y⟩
    | beta a c =>
      obtain ⟨_,f,x⟩ := left (.lam a)
      obtain ⟨_,g,y⟩ := right c
      obtain ⟨_,r,t⟩ := x.expose
      refine ⟨_,(Red.app (f.trans r) g).trans (Red.beta _ _),t.sub ?_⟩
      rintro (_|k)
      · exact y
      · exact .var _
  | cell n a c => exact ⟨_,.refl,.cell n (a.trans d.red) c⟩
  | tape n a c => exact ⟨_,.refl,.tape n (a.trans d.red) c⟩

theorem red (h : Mirror b p q) (r : Red p u) : ∃ v, Red q v ∧ Mirror b u v := by
  induction r generalizing q with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,d,e⟩ := h.step a
    obtain ⟨_,g,k⟩ := ih e
    exact ⟨_,d.trans g,k⟩

end Mirror
end TLCA18.Series
