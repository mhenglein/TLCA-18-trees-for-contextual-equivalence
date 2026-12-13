import HitTrack

/-! Only positive, finite tests. Neither activity nor the colors of the
positions enter the enumeration of positions visible at both endpoints. -/
namespace TLCA18.Hits
open Interaction T Index Degree Oracle Series Ribbon
open Tagged (Record opposite oppositeP)
open Divergent (leftInput rightInput)

def showsAt (s : Store) (i : Nat) (p : T) (w : Record) :=
  acceptsPath (system s) allow (s.body i) w.1 w.2.2.1 && w.2.1.all (Hits.decideX (system s)) &&
    decide (markSpine (decorate (R i) w.1) w.2.1 ∈ wave p w.2.2.2)

theorem showsAt_iff {s i p} : Shows s i p ↔ ∃ w, showsAt s i p w = true := by
  simp only [showsAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Hits.decideX_spec]
  constructor
  · rintro ⟨t,l,⟨r,h⟩,x,d⟩
    obtain ⟨a,b⟩ := wave_complete d
    exact ⟨(t,l,r,a),⟨h,x⟩,b⟩
  · rintro ⟨w,⟨h,x⟩,b⟩
    exact ⟨w.1,w.2.1,⟨_,h⟩,x,wave_sound b⟩

theorem showsAtP (s : Store) : P (fun z : Nat × T × Record => showsAt s z.1 z.2.1 z.2.2) := by
  have r : P (fun z : T × List T => markSpine z.1 z.2) := by
    apply P.foldList (f := fun _ a b => b ⬝ a) P.self.snd P.self.fst
    numeric []
  have x : P (fun z : Nat × T × Record => z.2.2) := P.self.snd.snd
  have d : P (fun z : Nat × T × Record => decorate (R z.1) z.2.2.1) :=
    (x.fst.app (P.self.fst.rightN.leftN.plus (P.const 1)).numeral).app
      (P.self.fst.rightN.rightN.plus (P.const 1)).numeral
  unfold showsAt
  exact (((unrestrictedP (system s)).comp ((s.eff.comp P.self.fst).mk (x.fst.mk x.snd.snd.fst))).conj
    (x.snd.fst.all ((Hits.decideXP (system s)).comp P.self.snd))).conj
      ((r.comp (d.mk x.snd.fst)).mem
        (P.self.snd.fst.waveN x.snd.snd.snd))


abbrev Evidence := Nat × Nat × Nat × Record × Record

def test (s : Store) (z : Nat) (w : Evidence) :=
  let g := pair (L (L z)) (R z)
  let i := w.2.1
  let j := w.2.2.1
  let n := R (L z)
  decide (R i = g) && decide (R j = g) && opposite i j &&
    showsAt s i (plug w.1 (leftInput n)) w.2.2.2.1 &&
    showsAt s j (plug w.1 (rightInput n)) w.2.2.2.2

theorem testP (s : Store) : P (fun z : Nat × Evidence => test s z.1 z.2) := by
  have i : P (fun z : Nat × Evidence => z.2.2.1) := P.self.snd.snd.fst
  have j : P (fun z : Nat × Evidence => z.2.2.2.1) := P.self.snd.snd.snd.fst
  have g : P (fun z : Nat × Evidence => pair (L (L z.1)) (R z.1)) :=
    P.self.fst.leftN.leftN.pairing P.self.fst.rightN
  have n : P (fun z : Nat × Evidence => R (L z.1)) := P.self.fst.leftN.rightN
  have c : P (fun z : Nat × Evidence => z.2.1) := P.self.snd.fst
  have t : P (fun z : Nat × Evidence => z.2.2.2.2) := P.self.snd.snd.snd.snd
  exact ((((i.rightN.test g).conj (j.rightN.test g)).conj (oppositeP.comp (i.mk j))).conj
    ((showsAtP s).comp (i.mk ((plugP.comp (c.mk n.leftN.decode)).mk t.fst)))).conj
    ((showsAtP s).comp (j.mk ((plugP.comp (c.mk n.rightN.decode)).mk t.snd)))

def positions (s : Store) (z : Nat) :=
  Visible s (leftInput (R (L z))) (rightInput (R (L z))) (pair (L (L z)) (R z))

theorem verify (s : Store) (z : Nat) : (∃ k, test s z (read k) = true) ↔ positions s z := by
  simp only [positions,Visible,showsAt_iff,test,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨k,⟨⟨⟨a,b⟩,d⟩,f⟩,h⟩
    let w : Evidence := read k
    exact ⟨w.1,w.2.1,w.2.2.1,a,b,d,⟨w.2.2.2.1,f⟩,⟨w.2.2.2.2,h⟩⟩
  · rintro ⟨c,i,j,a,b,d,⟨u,f⟩,⟨v,h⟩⟩
    exact ⟨code (c,i,j,u,v),by rw [Index.recover]; exact ⟨⟨⟨⟨a,b⟩,d⟩,f⟩,h⟩⟩

theorem search {f : Nat × Evidence → Bool} {Q : Pred} (h : P f)
    (ok : ∀ z, (∃ k, f (z,read k) = true) ↔ Q z) : CE zero Q := by
  have p : P (fun z : Nat × Nat => f (z.1,read z.2)) :=
    h.comp (P.self.fst.mk P.self.snd.decode)
  exact ce_iff.mpr ((project (q := fun n k => f (n,read k) = true)
    (basic p)).congr ok)

theorem positionsCE (s : Store) : CE zero (positions s) :=
  search (testP s) (verify s)

end TLCA18.Hits
