import TuringCompare

/-! Finite derivations use a gate on tape exchanges. The public
parameter uses the constantly open gate. The comparison algorithm
uses a gate which opens only on a pair of agreeing suffixes. -/
namespace TLCA18.Series
open Interaction T Index Ber Degree

structure System where
  m : Bank
  tape : Nat → Nat → Nat → T
  eff : P (fun z : Nat × Nat × Nat => tape z.1 z.2.1 z.2.2)

abbrev Gate := Nat → Bool
def allow : Gate := fun _ => true
def endAt (w : System) (side : Nat) (e : Edge) :=
  lit e.2.2.2.2.2 (w.tape side (L (a e)) (R (a e)))
def exchange (w : System) (e : Edge) :=
  (decide (src e = endAt w 0 e) && decide (dst e = endAt w 1 e)) ||
  (decide (src e = endAt w 1 e) && decide (dst e = endAt w 0 e))
def stepOK (w : System) (g : Gate) (e : Edge) :=
  valid w.m e || (g (a e) && exchange w e)
def attach (w : System) (g : Gate) (e : Edge) (r : T × Nat) :=
  (src e, code (stepOK w g e && decide (r.1 = dst e) && decide (r.2 = 1)))
def acceptsPath (w : System) (g : Gate) (p q : T) (l : Path) :=
  decide (l.foldr (attach w g) (q,1) = (p,1))
def Route (w : System) (g : Gate) (p q : T) := ∃ l, acceptsPath w g p q l = true

variable {w : System} {g : Gate} {p q t u v : T} {e : Edge} {l : Path}

theorem empty : acceptsPath w g p q [] = true ↔ q = p := by simp [acceptsPath]
theorem more : acceptsPath w g p q (e::l) = true ↔
    src e = p ∧ stepOK w g e = true ∧ acceptsPath w g (dst e) q l = true := by
  unfold acceptsPath
  rw [List.foldr_cons]
  cases l.foldr (attach w g) (q,1)
  simp only [attach,decide_eq_true_eq,Prod.mk.injEq,codeBit,Bool.and_eq_true,and_assoc]

theorem Route.refl (p : T) : Route w g p p := ⟨[],empty.mpr rfl⟩

theorem Route.single (h : stepOK w g e = true) : Route w g (src e) (dst e) :=
  ⟨[e],more.mpr ⟨rfl,h,empty.mpr rfl⟩⟩

theorem Route.trans (h : Route w g p q) (j : Route w g q t) : Route w g p t := by
  obtain ⟨l,x⟩ := h
  obtain ⟨k,y⟩ := j
  refine ⟨l ++ k,?_⟩
  induction l generalizing p with
  | nil => cases empty.mp x; exact y
  | cons e l ih =>
    obtain ⟨u,v,z⟩ := more.mp x
    exact more.mpr ⟨u,v,ih z⟩

theorem plain (h : Degree.D w.m p q) : Route w g p q := by
  refine Degree.D.fold (r := Route w g) Route.refl ?_ h
  exact fun e a _ b => (Route.single (e := e) (by simp [stepOK,a])).trans b

theorem Route.beta (h : Red p q) : Route w g p q ∧ Route w g q p :=
  ⟨plain (Degree.D.beta h).1,plain (Degree.D.beta h).2⟩

theorem Route.cell (w : System) (i j : Nat) (l : Frames) :
    Route w g (lit l (w.m.term i)) (lit l (w.m.term j)) := plain (Degree.D.tag _ _ _ _)

theorem Route.swap (w : System) {i k : Nat} (l : Frames) (h : g (pair i k) = true) :
    Route w g (lit l (w.tape 0 i k)) (lit l (w.tape 1 i k)) ∧
    Route w g (lit l (w.tape 1 i k)) (lit l (w.tape 0 i k)) := by
  let x := lit l (w.tape 0 i k)
  let y := lit l (w.tape 1 i k)
  constructor
  · exact Route.single (e := (x,y,pair i k,0,0,l)) (by
      simp [stepOK,exchange,endAt,src,dst,a,h,x,y])
  · exact Route.single (e := (y,x,pair i k,0,0,l)) (by
      simp [stepOK,exchange,endAt,src,dst,a,h,x,y])

/-- Eliminate a path by giving a transitive relation containing its generators. -/
theorem Route.ind {r : T → T → Prop} (h : Route w g p q)
    (z : ∀ p, r p p) (join : ∀ {p q t}, r p q → r q t → r p t)
    (base : ∀ {p q}, Degree.D w.m p q → r p q)
    (swap : ∀ i k l, g (pair i k) = true →
      r (lit l (w.tape 0 i k)) (lit l (w.tape 1 i k)) ∧
      r (lit l (w.tape 1 i k)) (lit l (w.tape 0 i k))) : r p q := by
  obtain ⟨l,x⟩ := h
  induction l generalizing p with
  | nil => cases empty.mp x; apply z
  | cons e l ih =>
    obtain ⟨rfl,v,b⟩ := more.mp x
    refine join ?_ (ih b)
    simp only [stepOK,exchange,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
    rcases v with d|⟨h,y⟩
    · exact base (Degree.D.single d)
    have d := swap (L (a e)) (R (a e)) e.2.2.2.2.2 (by simpa using h)
    rcases y with ⟨x,y⟩|⟨x,y⟩
    · rw [x,y]; exact d.1
    · rw [x,y]; exact d.2

theorem Route.symm (h : Route w g p q) : Route w g q p :=
  h.ind (r := fun u v => Route w g v u) Route.refl (fun a b => b.trans a)
    (fun d => plain d.symm) (fun _ _ l d => (Route.swap w l d).symm)

theorem Route.frame (h : Route w g p q) (k : Nat × T) :
    Route w g (Ber.frame k p) (Ber.frame k q) :=
  h.ind (r := fun u v => Route w g (Ber.frame k u) (Ber.frame k v))
    (fun _ => .refl _) Route.trans (fun d => plain (d.frame k))
    (fun _ _ l d => Route.swap w (k::l) d)

theorem Route.wrap (h : Route w g p q) (l : Frames) : Route w g (lit l p) (lit l q) := by
  induction l with
  | nil => exact h
  | cons k _ ih => exact ih.frame k

theorem Route.lam (h : Route w g p q) : Route w g (.lam p) (.lam q) := h.frame (2,ident)
theorem Route.app (h : Route w g p q) (j : Route w g u v) : Route w g (p ⬝ u) (q ⬝ v) :=
  Route.trans (q := q ⬝ u) (h.frame (0,u)) (j.frame (1,q))

end TLCA18.Series
