import BerEvents

/-! An infinite run with recurring root contractions. The quantified
conclusion concerns every beta reduct, including those off the run. -/
namespace TLCA18.Ber
open Interaction T Realizer Coding

theorem topHead {p : T} : Top p ↔ ∃ q, Hs p q ∧ TopForm q := by
  constructor
  · rintro ⟨t,r,h⟩
    obtain ⟨q,d,e⟩ := r.factor
    refine ⟨q,d,?_⟩
    cases e with
    | var | lam => trivial
    | app f _ => exact fun x => h (CanLam.forward f.red x)
  · rintro ⟨_,d,h⟩; exact ⟨_,d.red,h⟩

theorem recurring (p : Nat → T)
    (again : ∀ n, ∃ b u m, Hs (p n) (.lam b ⬝ u) ∧ Hs (b.inst u) (p m)) :
    Root (p 0) := by
  let live (q : T) := ∃ n, Hs q (p n)
  have step {q : T} (a : live q) : ∃ t, H q t ∧ live t := by
    obtain ⟨n,h⟩ := a
    generalize e : p n = r at h
    cases h with
    | step g j => exact ⟨_,g,n,e.symm ▸ j⟩
    | refl =>
      obtain ⟨b,u,m,x,y⟩ := again n
      rw [e] at x
      generalize f : lam b ⬝ u = a at x
      cases x with
      | refl => exact ⟨_,f ▸ H.root (b := b) (u := u),m,y⟩
      | step g j => exact ⟨_,g,m,(f.symm ▸ j : Hs _ (lam b ⬝ u)).trans (.step .root y)⟩
  have keep {t u : T} (d : Hs t u) (a : live t) : live u := by
    induction d with
    | refl => exact a
    | step g _ ih =>
      obtain ⟨_,r,k⟩ := step a
      cases r.det g
      exact ih k
  apply root_iff.mpr
  intro h
  obtain ⟨_,d,z⟩ := topHead.mp h
  obtain ⟨n,t⟩ := keep d ⟨0,.refl⟩
  obtain ⟨_,_,_,r,_⟩ := again n
  exact z.preserve (Hs.red (t.trans r)) ⟨_,.refl⟩

def engine (f s : T) :=
  lam (lam (lam (f ⬝ .var 1 ⬝ .var 0 ⬝
    lam (.var 3 ⬝ .var 3 ⬝ .var 2 ⬝ (s ⬝ .var 1) ⬝ ident) ⬝
    (.var 2 ⬝ .var 2 ⬝ .var 1 ⬝ (s ⬝ .var 0)))))

def runAt (f s x k : T) := engine f s ⬝ engine f s ⬝ x ⬝ k
def row (f s x : T) := runAt f s x (church 0) ⬝ ident

theorem idClosed : ident.Closed := by simp [ident,Closed,Scoped]

variable {f s x k : T}

theorem engineClosed (a : f.Closed) (b : s.Closed) : (engine f s).Closed := by
  unfold engine
  have u := a.scoped 3
  have v := b.scoped 3
  have w := b.scoped 4
  have i := idClosed.scoped 4
  simp [Closed,Scoped,u,v,w,i]

theorem runClosed (a : f.Closed) (b : s.Closed) (c : x.Closed) (d : k.Closed) :
    (runAt f s x k).Closed :=
  let h := engineClosed a b
  ((h.app h).app c).app d

theorem rowClosed (a : f.Closed) (b : s.Closed) (c : x.Closed) : (row f s x).Closed :=
  (runClosed a b c (churchClosed 0)).app idClosed

/-- Each round passes through a whole-term redex before making its choice. -/
theorem engineStep (a : f.Closed) (b : s.Closed) (c : x.Closed) (d : k.Closed) :
    ∃ t, Hs (runAt f s x k) (lam t ⬝ k) ∧ Hs (t.inst k)
      (f ⬝ x ⬝ k ⬝ lam (runAt f s x (s ⬝ k) ⬝ ident) ⬝ runAt f s x (s ⬝ k)) := by
  have e := engineClosed a b
  refine ⟨_,.step (.left (.left .root)) (.step (.left .root) .refl),?_⟩
  simp only [inst,T.sub,up,ext,T.ren,a.sub,b.sub,c.ren,c.sub,e.ren,e.sub,idClosed.sub,d.ren]
  exact .refl

/-- The true branch consumes the pending argument and installs a fresh one.
The false branch leaves that argument in place. -/
def Rounds (p : Nat → T) (g : Nat → Bool) :=
  ∀ n, ∃ t u, Hs (p n) (lam t ⬝ u) ∧ Hs (t.inst u)
    (if g n then lam (p (n+1) ⬝ ident) else p (n+1))

def Running (p : Nat → T) (n : Nat) := p n ⬝ ident

variable {p : Nat → T} {g : Nat → Bool}

theorem rounds (a : f.Closed) (d : holds g (f ⬝ x)) (b : s.Closed)
    (u : holds Nat.succ s) (c : x.Closed) :
    Rounds (fun n => runAt f s x (tick s n)) g := by
  intro n
  obtain ⟨h,v⟩ := ticks b u n
  obtain ⟨t,r,q⟩ := engineStep a b c h
  have k := runClosed a b c (b.app h)
  have j : (lam (runAt f s x (s ⬝ tick s n) ⬝ ident)).Closed :=
    (k.app idClosed).scoped 1
  exact ⟨t,_,r,q.trans (d h v j k)⟩

theorem reachesNext (h : Rounds p g) (c : ∀ n, (p n).Closed) (n m : Nat)
    (le : n ≤ m) : Hs (Running p n) (Running p m) := by
  induction le with
  | refl => exact .refl
  | @step m _ ih =>
    obtain ⟨_,_,a,b⟩ := h m
    have z : Hs (p m) _ := a.trans (.step .root b)
    refine ih.trans ((z.left ident).trans ?_)
    split
    · refine .step .root ?_
      rw [((c _).app idClosed).inst]
      exact .refl
    · exact .refl

theorem finiteEvents (h : Rounds p g) (c : ∀ n, (p n).Closed) (q : Quiet g) :
    ∃ t, Root t ∧ Hs (Running p 0) (t ⬝ ident) := by
  obtain ⟨m,e⟩ := q
  refine ⟨_,?_,reachesNext h c 0 m (Nat.zero_le _)⟩
  apply recurring (fun i => p (m+i))
  intro i
  obtain ⟨_,_,a,b⟩ := h (m+i)
  rw [e _ (by omega),ite_eq_right (by decide)] at b
  exact ⟨_,_,i+1,a,b⟩

theorem infiniteEvents (h : Rounds p g) (c : ∀ n, (p n).Closed) (q : ¬ Quiet g) :
    Root (Running p 0) := by
  apply recurring (Running p)
  intro n
  have some : ∃ m, n ≤ m ∧ g m = true := by
    apply Classical.byContradiction
    exact fun bad => q ⟨n,fun m l => Bool.eq_false_iff.mpr (fun e => bad ⟨m,l,e⟩)⟩
  obtain ⟨m,l,d⟩ := some
  obtain ⟨_,_,a,b⟩ := h m
  rw [ite_eq_left d] at b
  have z : Hs (p m) _ := a.trans (.step .root b)
  refine ⟨_,ident,m+1,(reachesNext h c n m l).trans (z.left _),?_⟩
  rw [((c _).app idClosed).inst]
  exact .refl

theorem dichotomy (a : f.Closed) (d : holds g (f ⬝ x)) (b : s.Closed)
    (u : holds Nat.succ s) (c : x.Closed) :
    (Quiet g → ∃ t, Root t ∧ Hs (row f s x) (t ⬝ ident)) ∧
    (¬ Quiet g → Root (row f s x)) := by
  have cl (n) := runClosed a b c (ticks b u n).1
  have h := rounds a d b u c
  exact ⟨finiteEvents h cl,infiniteEvents h cl⟩

end TLCA18.Ber
