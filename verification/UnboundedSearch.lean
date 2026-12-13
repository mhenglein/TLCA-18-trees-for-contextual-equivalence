import SearchProgram
import Hierarchy

/-! Iterate the stage program. At least one deterministic head step is
taken in each round. An infinite run excludes every finite reduction
to a lambda by weak head factorization. -/
namespace TLCA18.Realizer
open Interaction T Coding Classification

variable {f s x k : T} {g : Nat → Nat → Bool}

def worker (f s : T) :=
  lam (lam (lam (f ⬝ .var 1 ⬝ .var 0 ⬝ church 0 ⬝
    (.var 2 ⬝ .var 2 ⬝ .var 1 ⬝ (s ⬝ .var 0)))))

def cycleAt (f s x k : T) :=
  worker f s ⬝ worker f s ⬝ x ⬝ k

def launch (f s : T) := lam (cycleAt f s (.var 0) (church 0))

theorem workerClosed (a : f.Closed) (b : s.Closed) : (worker f s).Closed := by
  have c := (churchClosed 0).scoped 3
  change (((f.Scoped 3 ∧ 1 < 3) ∧ 0 < 3) ∧ (church 0).Scoped 3) ∧
    ((2 < 3 ∧ 2 < 3) ∧ 1 < 3) ∧ s.Scoped 3 ∧ 0 < 3
  exact ⟨⟨⟨⟨a.scoped _,by decide⟩,by decide⟩,c⟩,by exact ⟨by decide,b.scoped _,by decide⟩⟩

theorem cycleClosed (a : f.Closed) (b : s.Closed) (c : x.Closed) (d : k.Closed) :
    (cycleAt f s x k).Closed :=
  let h := workerClosed a b
  ((h.app h).app c).app d

theorem launchClosed (a : f.Closed) (b : s.Closed) : (launch f s).Closed :=
  let h := (workerClosed a b).scoped 1
  ⟨⟨⟨h,h⟩,Nat.zero_lt_succ _⟩,(churchClosed 0).scoped 1⟩

theorem enterCycle (a : f.Closed) (b : s.Closed) (x : T) :
    Hs (launch f s ⬝ x) (cycleAt f s x (church 0)) := by
  refine .step .root ?_
  simp only [cycleAt,inst,sub_app,sub_var,ext,(workerClosed a b).sub,(churchClosed 0).sub]
  exact .refl

theorem unfoldCycle (a : f.Closed) (b : s.Closed) (c : x.Closed) (k : T) :
    ∃ m, H (cycleAt f s x k) m ∧ Hs m
      (f ⬝ x ⬝ k ⬝ church 0 ⬝ cycleAt f s x (s ⬝ k)) := by
  have w := workerClosed a b
  have z := churchClosed 0
  refine ⟨_,.left (.left .root),.step (.left .root) (.step .root ?_)⟩
  simp only [inst,T.sub,up,ext,T.ren,a.sub,b.sub,c.ren,c.sub,w.ren,w.sub,z.sub]
  exact .refl

/-- A sequence advancing by nonempty head reductions never reaches a
lambda, even when reachability is tested using full beta reduction. -/
theorem forever (p : Nat → T)
    (more : ∀ n, ∃ u, H (p n) u ∧ Hs u (p (n+1))) : ¬ CanLam (p 0) := by
  let live (t : T) := ∃ n, Hs t (p n)
  have advance {t : T} (h : live t) : ∃ u, H t u ∧ live u := by
    obtain ⟨n,d⟩ := h
    generalize e : p n = q at d
    cases d with
    | refl =>
      obtain ⟨u,g,j⟩ := more n
      exact ⟨u,e ▸ g,n+1,j⟩
    | step g j => exact ⟨_,g,n,e.symm ▸ j⟩
  have keep {t u : T} (d : Hs t u) (h : live t) : live u := by
    induction d with
    | refl => exact h
    | step g _ ih =>
      obtain ⟨_,r,k⟩ := advance h
      cases r.det g
      exact ih k
  rintro ⟨_,r⟩
  obtain ⟨_,d,_⟩ := r.head_lam
  obtain ⟨_,g,_⟩ := advance (keep d ⟨0,.refl⟩)
  cases g

def tick (s : T) : Nat → T
  | 0 => church 0
  | n+1 => s ⬝ tick s n

theorem ticks (b : s.Closed) (u : holds Nat.succ s) (n : Nat) :
    (tick s n).Closed ∧ holds n (tick s n) := by
  induction n with
  | zero => exact ⟨churchClosed 0,numeral 0⟩
  | succ n ih => exact ⟨b.app ih.1,u ih.1 ih.2⟩

def roundAt (f s : T) (i n : Nat) := cycleAt f s (church i) (tick s n)

theorem roundStep (a : f.Closed) (d : holds g f) (b : s.Closed) (u : holds Nat.succ s)
    (i n : Nat) : ∃ m, H (roundAt f s i n) m ∧ Hs m
      (if g i n then church 0 else roundAt f s i (n+1)) := by
  obtain ⟨c,k⟩ := ticks b u n
  obtain ⟨m,r,e⟩ := unfoldCycle a b (churchClosed i) (tick s n)
  have j := cycleClosed a b (churchClosed i) (b.app c)
  exact ⟨m,r,e.trans (d (churchClosed i) (numeral i) c k (churchClosed 0) j)⟩

theorem find (a : f.Closed) (d : holds g f) (b : s.Closed) (u : holds Nat.succ s)
    (i : Nat) : Red (launch f s ⬝ church i) (church 0) ↔ ∃ n, g i n = true := by
  have begin : Hs (launch f s ⬝ church i) (roundAt f s i 0) := enterCycle a b _
  constructor
  · intro r
    apply Classical.byContradiction
    intro bad
    have more (n : Nat) : ∃ m, H (roundAt f s i n) m ∧ Hs m (roundAt f s i (n+1)) := by
      simpa only [ite_eq_right (show ¬ g i n = true from fun h => bad ⟨n,h⟩)] using roundStep a d b u i n
    exact forever _ more (CanLam.forward begin.red ⟨_,r⟩)
  · rintro ⟨n,h⟩
    have hits (k m : Nat) (e : g i (k+m) = true) : Hs (roundAt f s i k) (church 0) := by
      induction m generalizing k with
      | zero =>
        obtain ⟨_,r,t⟩ := roundStep a d b u i k
        rw [Nat.add_zero] at e
        exact .step r (by simpa only [ite_eq_left e] using t)
      | succ m ih =>
        obtain ⟨_,r,t⟩ := roundStep a d b u i k
        refine .step r (t.trans ?_)
        split
        · exact .refl
        · apply ih
          rwa [show k+1+m = k+(m+1) by omega]
    exact Hs.red (begin.trans (hits 0 n (by simpa using h)))

theorem unbounded (h : Real g) :
    ∃ t : T, t.Closed ∧ ∀ i, Red (t ⬝ church i) (church 0) ↔ ∃ n, g i n = true := by
  obtain ⟨f,a,d⟩ := h
  obtain ⟨s,b,u⟩ := Real.succ
  exact ⟨_,launchClosed a b,find a d b u⟩

theorem delayed : ∃ t : T, t.Closed ∧ ∀ i, Red (t ⬝ church i) (church 0) := by
  obtain ⟨t,a,d⟩ := unbounded Real.natEq
  exact ⟨t,a,fun i => (d i).mpr ⟨i,decide_eq_true rfl⟩⟩

theorem empty : ∃ t : T, t.Closed ∧ ∀ i, ¬ CanLam (t ⬝ church i) := by
  obtain ⟨f,a,d⟩ := (show Real (fun _ _ : Nat => false) by assemble [Real.no])
  obtain ⟨s,b,u⟩ := Real.succ
  refine ⟨_,launchClosed a b,fun i h => ?_⟩
  exact forever (roundAt f s i) (fun n => roundStep a d b u i n)
    (CanLam.forward (enterCycle a b _).red h)

/-- The original numerical representation hypothesis, now a conclusion. -/
theorem searchTerm : ∃ t, Coding.Represents t := unbounded Real.search

/-- A single closed representative works for both applications. No
program index, closed representative or diagonal family is assumed. -/
theorem both :
    ∃ t, Coding.Represents t ∧
      (∀ f : Levels.Input, Returns (fun p => Diagonal.membership quoteData t f p = true) ∧
        (Recovers (fun p => Diagonal.membership quoteData t f p = true) ↔ Levels.TrueRows f)) ∧
      Recovers (fun p => Hierarchy.explicit t p = true) ∧
      ∀ n, ¬ Sites.Enough (fun p => Hierarchy.explicit t p = true) n := by
  obtain ⟨t,h⟩ := searchTerm
  exact ⟨t,h,Coding.reductionFor h,Hierarchy.effective h⟩

end TLCA18.Realizer
