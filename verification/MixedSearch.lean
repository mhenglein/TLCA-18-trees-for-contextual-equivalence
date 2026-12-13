import DivergentProjection

/-! A computable family of closed terms whose relative activity is
the complement of the ordinary jump, simultaneously for every X. -/
namespace TLCA18.Mixed
open Interaction T Coding Index Realizer Ber Oracle Spectrum Divergent

theorem rejectFamily : ∃ t : Nat → T, P t ∧ ∀ n, (t n).Closed ∧
    ∀ X, SA X (t n) ↔ ¬ first n := by
  obtain ⟨g,pr,d⟩ := ground (jumpCE zero)
  obtain ⟨f,a,r⟩ := realGrid pr
  obtain ⟨s,b,v⟩ := Real.succ
  let q := pad 3 ident
  let p (n : Nat) := firstWorker (f ⬝ church n) s
  have c : q.Closed := pad_closed idClosed _
  have pp : P p := by
    have t := (P.const f).app churchP
    exact (((t.app (P.const _)).app (P.const _)).app (P.const _)).lam.lam.lam
  refine ⟨fun n => starts (p n) q (church 0),
    ((pp.app pp).app (P.const q)).app (P.const _),fun n => ?_⟩
  have a' := a.app (churchClosed n)
  have e : (p n).Closed := (workersClosed a' b).1
  have w : holds (fun k => g (n,k)) (f ⬝ church n) := r (churchClosed n) (numeral n)
  let u k := starts (p n) q (tick s k)
  have closed (k) : (u k).Closed := ((e.app e).app c).app (ticks b v k).1
  have target : Hs (grows (p n) q (church 0)) ident :=
    pad_run idClosed [p n,q,church 0]
  have step (k) : ∃ t, Hs (u k) (lam t ⬝ tick s k) ∧
      Hs (t.inst (tick s k)) (if g (n,k) then ident else u (k+1)) := by
    obtain ⟨t,l,z⟩ := firstStep a' b e c rfl (tick s k)
    obtain ⟨x,y⟩ := ticks b v k
    have m : (grows (p n) q (church 0)).Closed := ((c.app e).app c).app (churchClosed 0)
    refine ⟨t,l,?_⟩
    rw [z]
    apply (w x y m (closed (k+1))).trans
    split
    · exact target
    · exact .refl
  refine ⟨closed 0, fun X => ?_⟩
  change SA X (u 0) ↔ ¬ jump zero n
  rw [d]
  constructor
  · intro active hit
    have z := switchRun u ident (g := fun k => g (n,k)) (fun k => by
      obtain ⟨_,a₁,a₂⟩ := step k
      exact a₁.trans (.step .root a₂)) hit
    exact activeDiverges active ⟨_,z.red,.inr ⟨_,rfl⟩⟩
  · intro miss
    refine ⟨_,.refl,.root (recurring u (fun k => ?_))⟩
    obtain ⟨_,a₁,a₂⟩ := step k
    have neg : g (n,k) ≠ true := fun h => miss ⟨_,h⟩
    exact ⟨_,_,k+1,a₁,by simpa only [ite_eq_right neg] using a₂⟩

end TLCA18.Mixed
