import HitData

namespace TLCA18.Ribbon
open Interaction T Index Ber Degree Oracle Realizer

/-! A four-argument stream driver.  The third bound argument `n` carries the
position marker, and the fourth bound argument `c` is the continuation.  The
extra lambda in the recursive tail is exactly the successor of
`Labels.numeral`. -/

def emit (g s m : T) :=
  lam (lam (lam (lam
    (.var 0 ⬝ (g ⬝ .var 2 ⬝ m ⬝ .var 1) ⬝
      (.var 3 ⬝ .var 3 ⬝ (s ⬝ .var 2) ⬝ (lam (.var 2)))))))

def stream (g s m : T) (i : Nat) :=
  emit g s m ⬝ emit g s m ⬝ tick s i ⬝ tag i

theorem emitClosed {g s m : T} (a : g.Closed) (b : s.Closed) (c : m.Closed) :
    (emit g s m).Closed := by
  have u := a.scoped 4
  have v := b.scoped 4
  have w := c.scoped 4
  simp [emit,Closed,Scoped,u,v,w]

theorem streamClosed {g s m : T} (a : g.Closed) (b : s.Closed) (c : m.Closed)
    (u : holds Nat.succ s) (i : Nat) :
    (stream g s m i).Closed := by
  have e := emitClosed a b c
  exact (((e.app e).app (ticks b u i).1).app (Labels.numeralClosed _))

theorem streamStep {g s m : T} (a : g.Closed) (b : s.Closed) (c : m.Closed)
    (u : holds Nat.succ s) (i : Nat) :
    Hs (stream g s m i)
      (dual (g ⬝ tick s i ⬝ m ⬝ tag i) (stream g s m (i+1))) := by
  have e := emitClosed a b c
  have q := (ticks b u i).1
  have d := Labels.numeralClosed (i+1)
  refine .step (.left (.left .root)) (.step (.left .root) (.step .root ?_))
  simp only [stream, tag, inst, T.sub, up, ext, T.ren, e.ren, e.sub, a.sub, b.sub, c.sub,
    q.ren, q.sub, d.ren]
  have tick_succ : tick s (i+1) = s ⬝ tick s i := by rfl
  have tag_succ : Labels.numeral (i+1+1) = (Labels.numeral (i+1)).lam := by rfl
  rw [tick_succ, tag_succ]
  change Hs
    (dual (g ⬝ tick s i ⬝ m ⬝ Labels.numeral (i+1))
      (emit g s m ⬝ emit g s m ⬝ (s ⬝ tick s i) ⬝ (Labels.numeral (i+1)).lam))
    (dual (g ⬝ tick s i ⬝ m ⬝ Labels.numeral (i+1))
      (emit g s m ⬝ emit g s m ⬝ (s ⬝ tick s i) ⬝ (Labels.numeral (i+1)).lam))
  exact .refl

end TLCA18.Ribbon
