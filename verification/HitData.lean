import TaggedControls
import SeriesResult

namespace TLCA18.Ribbon
open Interaction T Index Ber Degree Oracle

def tag (n : Nat) := Labels.numeral (n+1)
def decorate (g : Nat) (t : T) := t ⬝ tag (L g) ⬝ tag (R g)

structure Store where
  body : Nat → T
  eff : P body
  closed : ∀ n, (body n).Closed
  dark : ∀ n, ¬ CanLam (body n)
  clean : ∀ n, Tagged.Clean (body n)
  tape : Nat → Nat → Nat → T
  tapeP : P (fun z : Nat × Nat × Nat => tape z.1 z.2.1 z.2.2)
  run : ∀ b e, Tape (tape b e) (fun k => decorate (pair e k) (body (pair b (pair e k))))

def cell (s : Store) (n : Nat) := decorate (R n) (s.body n)

end TLCA18.Ribbon
