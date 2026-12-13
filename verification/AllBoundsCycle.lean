import ActiveMachine

/-! Two closed searches exchange roles exactly when a witness exists.
Failure separates even the smallest and largest relative observations. -/
namespace TLCA18.Spectrum
open Interaction T Coding Index Realizer Ber

def firstWorker (f s : T) :=
  lam (lam (lam (f ⬝ .var 0 ⬝ (.var 1 ⬝ .var 2 ⬝ .var 1 ⬝ church 0) ⬝
    (.var 2 ⬝ .var 2 ⬝ .var 1 ⬝ (s ⬝ .var 0)))))

def secondWorker (f s : T) :=
  lam (lam (lam (f ⬝ .var 0 ⬝
    (.var 0 ⬝ fstK ⬝ (church 0 ⬝ addI ⬝ (.var 2 ⬝ .var 2 ⬝ .var 1 ⬝ church 0))) ⬝
    (.var 1 ⬝ .var 2 ⬝ .var 1 ⬝ (s ⬝ .var 0) ⬝ ident))))

def starts (p q k : T) := p ⬝ p ⬝ q ⬝ k
def grows (p q k : T) := q ⬝ p ⬝ q ⬝ k

variable {p q f s k : T} {g : Nat → Bool}

theorem workersClosed (a : f.Closed) (b : s.Closed) :
    (firstWorker f s).Closed ∧ (secondWorker f s).Closed := by
  have u := a.scoped 3
  have v := b.scoped 3
  have z := (churchClosed 0).scoped 3
  have w := addClosed.scoped 3
  have y := popClosed.scoped 3
  have i := idClosed.scoped 3
  simp [firstWorker,secondWorker,Closed,Scoped,u,v,z,w,y,i]

def unload (k t : T) := k ⬝ fstK ⬝ (church 0 ⬝ addI ⬝ t)

theorem firstStep (a : f.Closed) (b : s.Closed) (c : p.Closed) (d : q.Closed)
    (e : p = firstWorker f s) (k : T) :
    ∃ t, Hs (starts p q k) (lam t ⬝ k) ∧
      t.inst k = f ⬝ k ⬝ grows p q (church 0) ⬝ starts p q (s ⬝ k) := by
  unfold starts grows
  have h : ∃ t, Hs (firstWorker f s ⬝ p ⬝ q ⬝ k) (lam t ⬝ k) ∧
      t.inst k = f ⬝ k ⬝ (q ⬝ p ⬝ q ⬝ church 0) ⬝ (p ⬝ p ⬝ q ⬝ (s ⬝ k)) := by
    refine ⟨_,.step (.left (.left .root)) (.step (.left .root) .refl),?_⟩
    simp only [inst,T.sub,up,ext,T.ren,a.sub,b.sub,c.ren,c.sub,d.ren,d.sub,(churchClosed 0).sub]
  rwa [← e] at h

theorem secondStep (a : f.Closed) (b : s.Closed) (c : p.Closed) (d : q.Closed)
    (e : q = secondWorker f s) (k : T) :
    ∃ t, Hs (grows p q k) (lam t ⬝ k) ∧
      t.inst k = f ⬝ k ⬝ unload k (starts p q (church 0)) ⬝ (grows p q (s ⬝ k) ⬝ ident) := by
  have h : ∃ t, Hs (secondWorker f s ⬝ p ⬝ q ⬝ k) (lam t ⬝ k) ∧
      t.inst k = f ⬝ k ⬝ unload k (starts p q (church 0)) ⬝ (grows p q (s ⬝ k) ⬝ ident) := by
    refine ⟨_,.step (.left (.left .root)) (.step (.left .root) .refl),?_⟩
    simp only [inst,T.sub,up,ext,T.ren,a.sub,b.sub,c.ren,c.sub,d.ren,d.sub,(churchClosed 0).sub,
      addClosed.sub,popClosed.sub,idClosed.sub]
    rfl
  rwa [← e] at h
/-- Once a successful stage is known, follow the search from zero.
An earlier success also switches to exactly the same other initial state. -/
theorem switchRun (u : Nat → T) (v : T)
    (step : ∀ n, Hs (u n) (if g n then v else u (n+1)))
    (hit : ∃ n, g n = true) : Hs (u 0) v := by
  obtain ⟨n,w⟩ := hit
  have aux (k l) (e : g (k+l) = true) : Hs (u k) v := by
    induction l generalizing k with
    | zero => simpa [show g k = true from e] using step k
    | succ l ih =>
      apply (step k).trans
      split
      · exact .refl
      · exact ih _ (by rwa [show k+1+l = k+l.succ by omega])
  exact aux 0 n (by simpa using w)

def startA (f s : T) := starts (firstWorker f s) (secondWorker f s) (church 0)
def startB (f s : T) := grows (firstWorker f s) (secondWorker f s) (church 0)

theorem dichotomySearch (a : f.Closed) (b : s.Closed)
    (r : holds g f) (h : holds Nat.succ s) :
    let A := startA f s
    let B := startB f s
    ((∃ n, g n = true) → Hs A B ∧ Hs B A) ∧
    (¬ (∃ n, g n = true) → Root A ∧ ¬ SA AnyArg B) := by
  let p := firstWorker f s
  let q := secondWorker f s
  obtain ⟨c,d⟩ := workersClosed a b
  let u n := starts p q (tick s n)
  let v n := grows p q (tick s n)
  have uc (n) : (u n).Closed := ((c.app c).app d).app (ticks b h n).1
  have vc (n) : (v n).Closed := ((d.app c).app d).app (ticks b h n).1
  have leftRun (n) : ∃ t, Hs (u n) (lam t ⬝ tick s n) ∧
      Hs (t.inst (tick s n)) (if g n then v 0 else u (n+1)) := by
    obtain ⟨t,l,e⟩ := firstStep a b c d rfl (tick s n)
    obtain ⟨x,y⟩ := ticks b h n
    exact ⟨t,l,by rw [e]; exact r x y (vc 0) (uc (n+1))⟩
  have rightRun (n) : ∃ t, Hs (v n) (lam t ⬝ tick s n) ∧
      Hs (t.inst (tick s n))
        (if g n then unload (tick s n) (u 0) else v (n+1) ⬝ ident) := by
    obtain ⟨t,l,e⟩ := secondStep a b c d rfl (tick s n)
    obtain ⟨x,y⟩ := ticks b h n
    have w := (x.app popClosed).app (((churchClosed 0).app addClosed).app (uc 0))
    exact ⟨t,l,by rw [e]; exact r x y w ((vc (n+1)).app idClosed)⟩
  constructor
  · intro hit
    constructor
    · refine switchRun u (v 0) (fun n => ?_) hit
      obtain ⟨_,l,z⟩ := leftRun n
      exact l.trans (.step .root z)
    · refine switchRun (fun n => stack (v n) n) (u 0) (fun n => ?_) hit
      obtain ⟨_,l,z⟩ := rightRun n
      refine (stackRun (l.trans (.step .root z)) n).trans ?_
      cases g n
      · change Hs (stack (v (n+1) ⬝ ident) n) (stack (v (n+1)) (n+1))
        rw [Nat.add_comm n 1,stackAdd]
        exact .refl
      · exact popRun (ticks b h n).2 (numeral 0) (churchClosed 0) (uc 0) 0
  · intro miss
    have fails (n) : g n = false := Bool.eq_false_iff.mpr fun w => miss ⟨_,w⟩
    constructor
    · refine recurring u (fun n => ?_)
      obtain ⟨_,l,z⟩ := leftRun n
      exact ⟨_,_,n+1,l,by simpa only [fails,ite_eq_right (by decide : ¬false = true)] using z⟩
    · have run : Moves v id := by
        intro n
        obtain ⟨_,l,z⟩ := rightRun n
        simp only [fails,ite_eq_right (by decide : ¬false = true)] at z
        refine ⟨_,_,l,fun j h₁ _ => ?_⟩
        change j ≤ n at h₁
        simp only [id,show n+1-j = 1+(n-j) by omega,stackAdd _ 1,stack]
        exact stackRun z _
      intro active
      obtain ⟨l,w,_⟩ := floor_iff.mp active
      have t := w.forward (run.whole (l.length+1))
      have no := run.noLam (m := l.length+1) (b := l.length+1) (fun _ e => e)
      simp only [residual,id,Nat.sub_self,stack] at no
      exact Nat.not_succ_le_self _ (longFloor no _ t)

end TLCA18.Spectrum
