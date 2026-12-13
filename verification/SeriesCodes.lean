import SeriesPath

/-! The same finite path checker works with no restrictions or with
a finite list of oracle replies. At the path bound every lookup is
inside the supplied list. -/
namespace TLCA18.Series
open Interaction T Index Degree Oracle

theorem stepP (w : System) {α : Type} [Enc α] {g : α → Gate}
    (h : P (fun z : α × Nat => g z.1 z.2)) :
    P (fun z : α × Edge => stepOK w (g z.1) z.2) := by
  have base : P (valid w.m) := by
    unfold valid src dst
    apply P.disj
    · apply P.disj (markedP w.m)
      numeric [P.waveN]
    numeric [P.waveN]
  have side (b : Nat) : P (endAt w b) :=
    litP.comp (P.self.snd.snd.snd.snd.snd.mk
      (w.eff.comp ((P.const b).mk (P.self.snd.snd.fst.leftN.mk P.self.snd.snd.fst.rightN))))
  have x : P (exchange w) := by
    unfold exchange src dst
    exact ((P.self.fst.test (side 0)).conj (P.self.snd.fst.test (side 1))).disj
      ((P.self.fst.test (side 1)).conj (P.self.snd.fst.test (side 0)))
  exact (base.comp P.self.snd).disj
    ((h.comp (P.self.fst.mk P.self.snd.snd.snd.fst)).conj (x.comp P.self.snd))

theorem pathP (w : System) {α : Type} [Enc α] {g : α → Gate}
    {p q : α → T} {l : α → Path} (x : P p) (y : P q) (u : P l)
    (h : P (fun z : α × Nat => g z.1 z.2)) :
    P (fun z => acceptsPath w (g z) (p z) (q z) (l z)) := by
  unfold acceptsPath
  apply P.test _ (x.mk (P.const _))
  apply P.foldList (f := fun z => attach w (g z)) u (y.mk (P.const _))
  unfold attach src dst
  exact P.self.snd.fst.fst.mk (((((stepP w (g := g) h).comp
    (P.self.fst.mk P.self.snd.fst)).conj
      (P.self.snd.snd.fst.test P.self.snd.fst.snd.fst)).conj
      (P.self.snd.snd.snd.test (P.const 1))).encode)

theorem unrestrictedP (w : System) :
    P (fun z : T × T × Path => acceptsPath w allow z.1 z.2.1 z.2.2) :=
  pathP w (g := fun _ => allow) P.self.fst P.self.snd.fst P.self.snd.snd (P.const true)

def permit (r : List Nat) : Gate := fun i => decide (lookup r i = 1)
noncomputable def answersAt (S : Pred) : Gate := fun i => bit (S i)

theorem truncated {w : System} {p q : T} {l : Path} {S : Pred} {k : Nat}
    (h : PathOracle.bound l ≤ k) :
    acceptsPath w (permit (prefixOf S k)) p q l = true ↔
      acceptsPath w (answersAt S) p q l = true := by
  induction l generalizing p with
  | nil => rw [empty,empty]
  | cons e l ih =>
    change max (max (a e) (b e) + 1) (PathOracle.bound l) ≤ k at h
    have d : permit (prefixOf S k) (a e) = answersAt S (a e) := by
      apply Bool.eq_iff_iff.mpr
      have j : a e < k := by omega
      simp only [permit,answersAt,lookup_prefix j,decide_eq_true_eq,codeBit]
    rw [more,more,ih (by omega)]
    simp only [stepOK,d]

end TLCA18.Series
