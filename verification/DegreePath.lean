import Comparison

/-! A certificate for the auxiliary congruence. Frames here only rebuild
syntax around a closed constant. The external tests still use capture. -/
namespace TLCA18.Degree
open Interaction T Index Ber

structure Bank where
  term : Nat → T
  eff : P term
  closed : ∀ i, (term i).Closed
  dark : ∀ i, ¬ CanLam (term i)

abbrev Edge := T × T × Nat × Nat × Nat × Frames
abbrev Path := List Edge
def src (e : Edge) := e.1
def dst (e : Edge) := e.2.1
def a (e : Edge) := e.2.2.1
def b (e : Edge) := e.2.2.2.1
def lit (l : Frames) (p : T) := l.foldr Ber.frame p
def marked (m : Bank) (e : Edge) :=
  decide (src e = lit e.2.2.2.2.2 (m.term (a e))) &&
  decide (dst e = lit e.2.2.2.2.2 (m.term (b e)))
def valid (m : Bank) (e : Edge) :=
  marked m e || decide (dst e ∈ wave (src e) e.2.2.2.2.1) ||
  decide (src e ∈ wave (dst e) e.2.2.2.2.1)
def prepend (m : Bank) (e : Edge) (r : T × Nat) :=
  (src e, code (valid m e && decide (r.1 = dst e) && decide (r.2 = 1)))
def check (m : Bank) (p q : T) (l : Path) :=
  decide (l.foldr (prepend m) (q,1) = (p,1))
def D (m : Bank) (p q : T) := ∃ l, check m p q l = true

variable {m : Bank} {p q t u v : T} {e : Edge} {l : Path}

@[simp] theorem nil : check m p q [] = true ↔ q = p := by simp [check]
@[simp] theorem cons : check m p q (e::l) = true ↔
    src e = p ∧ valid m e = true ∧ check m (dst e) q l = true := by
  unfold check
  rw [List.foldr_cons]
  cases l.foldr (prepend m) (q,1)
  simp only [prepend,decide_eq_true_eq,Prod.mk.injEq,codeBit,Bool.and_eq_true,and_assoc]

theorem D.refl (p : T) : D m p p := ⟨[],nil.mpr rfl⟩
theorem D.single (h : valid m e = true) : D m (src e) (dst e) :=
  ⟨[e],cons.mpr ⟨rfl,h,nil.mpr rfl⟩⟩

theorem D.trans (h : D m p q) (g : D m q t) : D m p t := by
  obtain ⟨l,x⟩ := h
  obtain ⟨k,y⟩ := g
  refine ⟨l ++ k,?_⟩
  induction l generalizing p with
  | nil => cases nil.mp x; exact y
  | cons e l ih =>
    obtain ⟨u,v,w⟩ := cons.mp x
    exact cons.mpr ⟨u,v,ih w⟩

theorem D.fold {r : T → T → Prop} (z : ∀ p, r p p)
    (step : ∀ e, valid m e = true → ∀ t, r (dst e) t → r (src e) t)
    (h : D m p q) : r p q := by
  obtain ⟨l,x⟩ := h
  induction l generalizing p with
  | nil => cases nil.mp x; apply z
  | cons e l ih =>
    obtain ⟨rfl,v,w⟩ := cons.mp x
    exact step e v _ (ih w)

theorem D.beta (h : Red p q) : D m p q ∧ D m q p := by
  obtain ⟨k,d⟩ := wave_complete h
  exact ⟨D.single (e := (p,q,0,0,k,[])) (by simp [valid,dst,src,d]),
    D.single (e := (q,p,0,0,k,[])) (by simp [valid,dst,src,d])⟩

theorem D.tag (m : Bank) (i j : Nat) (l : Frames) :
    D m (lit l (m.term i)) (lit l (m.term j)) :=
  D.single (e := (lit l (m.term i),lit l (m.term j),i,j,0,l)) (by simp [valid,marked,src,dst,a,b])

theorem readEdge (h : valid m e = true) :
    (src e = lit e.2.2.2.2.2 (m.term (a e)) ∧ dst e = lit e.2.2.2.2.2 (m.term (b e))) ∨
    Red (src e) (dst e) ∨ Red (dst e) (src e) := by
  simp only [valid,marked,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,or_assoc] at h
  exact h.imp_right (Or.imp wave_sound wave_sound)

theorem D.symm (h : D m p q) : D m q p := by
  refine D.fold (r := fun u v => D m v u) D.refl ?_ h
  intro e he t ht
  apply ht.trans
  rcases readEdge he with ⟨x,y⟩|d|d
  · rw [x,y]; exact D.tag _ _ _ _
  · exact (D.beta d).2
  · exact (D.beta d).1

theorem D.frame (h : D m p q) (k : Nat × T) : D m (Ber.frame k p) (Ber.frame k q) := by
  have r {u v} (d : Red u v) : Red (Ber.frame k u) (Ber.frame k v) := by
    unfold Ber.frame
    split
    · exact d.left _
    split
    · exact d.right _
    exact d.lam
  refine D.fold (r := fun u v => D m (Ber.frame k u) (Ber.frame k v)) (fun _ => D.refl _) ?_ h
  intro e he t ht
  refine D.trans ?_ ht
  rcases readEdge he with ⟨x,y⟩|d|d
  · rw [x,y]; exact D.tag _ _ _ (k :: _)
  · exact (D.beta (r d)).1
  · exact (D.beta (r d)).2

theorem D.lam (h : D m p q) : D m (.lam p) (.lam q) := h.frame (2,ident)
theorem D.app (h : D m p q) (g : D m u v) : D m (p ⬝ u) (q ⬝ v) :=
  D.trans (q := q ⬝ u) (h.frame (0,u)) (g.frame (1,q))

theorem litP : P (fun z : Frames × T => lit z.1 z.2) := by
  apply P.foldList (f := fun _ => Ber.frame) P.self.fst P.self.snd
  unfold Ber.frame
  numeric []

theorem markedP (m : Bank) : P (marked m) := by
  unfold marked src dst a b
  exact (P.self.fst.test (litP.comp (P.self.snd.snd.snd.snd.snd.mk
    (m.eff.comp P.self.snd.snd.fst)))).conj (P.self.snd.fst.test
    (litP.comp (P.self.snd.snd.snd.snd.snd.mk (m.eff.comp P.self.snd.snd.snd.fst))))

theorem checkP (m : Bank) :
    P (fun z : T × T × Path => check m z.1 z.2.1 z.2.2) := by
  have v : P (valid m) := by
    unfold valid src dst
    apply P.disj
    · apply P.disj (markedP m)
      numeric [P.waveN]
    numeric [P.waveN]
  unfold check
  apply P.test _ (P.self.fst.mk (P.const _))
  apply P.foldList (f := fun _ => prepend m) P.self.snd.snd (P.self.snd.fst.mk (P.const _))
  unfold prepend src dst
  exact P.self.snd.fst.fst.mk ((((v.comp P.self.snd.fst).conj
    (P.self.snd.snd.fst.test P.self.snd.fst.snd.fst)).conj
      (P.self.snd.snd.snd.test (P.const 1))).encode)

end TLCA18.Degree
