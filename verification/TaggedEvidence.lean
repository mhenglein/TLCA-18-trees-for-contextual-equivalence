import TaggedTrack

/-! All tests in an exposure certificate are positive and finite.
The path under the marker can have an arbitrary length. -/
namespace TLCA18.Tagged
open Interaction T Index Degree Oracle

abbrev Record := T × List T × Path × Nat

def showsAt (s : Store) (i : Nat) (p : T) (w : Record) :=
  cert s.m (s.body i) w.1 w.2.2.1 && w.2.1.all (decideX s.m) &&
    decide (markSpine (w.1 ⬝ label i) w.2.1 ∈ wave p w.2.2.2)

theorem showsAt_iff {s i p} : Shows s i p ↔ ∃ w, showsAt s i p w = true := by
  simp only [showsAt,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,decideX_spec]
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
  unfold showsAt
  exact (((certP s.m).comp ((s.eff.comp P.self.fst).mk (x.fst.mk x.snd.snd.fst))).conj
    (x.snd.fst.all ((decideXP s.m).comp P.self.snd))).conj
      ((r.comp ((x.fst.app (labelP.comp P.self.fst)).mk x.snd.fst)).mem
        (P.self.snd.fst.waveN x.snd.snd.snd))

theorem oppositeP : P (fun z : Nat × Nat => opposite z.1 z.2) := by
  have e (x y : Bool) : (x == y) = decide (x = y) := by cases x <;> cases y <;> rfl
  simp only [opposite,e]
  exact ((P.self.fst.leftN.test (P.const 0)).test (P.self.snd.leftN.test (P.const 0))).neg

abbrev Input := T × T × List Nat
abbrev Evidence := Nat × Nat × Nat × Record × Record

def verify (x : Input) (s : Store) (w : Evidence) :=
  let i := w.2.1
  let j := w.2.2.1
  decide (R i = R j) && decide (R i ∈ List.range x.2.2.length) && opposite i j &&
    decide (lookup x.2.2 (R i) = 1) && showsAt s i (plug w.1 x.1) w.2.2.2.1 &&
    showsAt s j (plug w.1 x.2.1) w.2.2.2.2

theorem verifyP (s : Store) : P (fun z : Input × Evidence => verify z.1 s z.2) := by
  have i : P (fun z : Input × Evidence => z.2.2.1) := P.self.snd.snd.fst
  have j : P (fun z : Input × Evidence => z.2.2.2.1) := P.self.snd.snd.snd.fst
  have l : P (fun z : Input × Evidence => z.1.2.2) := P.self.fst.snd.snd
  have c : P (fun z : Input × Evidence => z.2.1) := P.self.snd.fst
  have t : P (fun z : Input × Evidence => z.2.2.2.2) := P.self.snd.snd.snd.snd
  exact (((((i.rightN.test j.rightN).conj (i.rightN.mem (lengthP l).range)).conj
    (oppositeP.comp (i.mk j))).conj ((lookupP l i.rightN).test (P.const 1))).conj
      ((showsAtP s).comp (i.mk ((plugP.comp (c.mk P.self.fst.fst)).mk t.fst)))).conj
        ((showsAtP s).comp (j.mk ((plugP.comp (c.mk P.self.fst.snd.fst)).mk t.snd)))

theorem verified (s : Store) (x : Input) :
    Separates s x.1 x.2.1 x.2.2 ↔ ∃ n, verify x s (read n) = true := by
  simp only [Separates,showsAt_iff,verify,Bool.and_eq_true,decide_eq_true_eq,List.mem_range]
  constructor
  · rintro ⟨c,i,j,a,b,d,e,⟨u,f⟩,⟨v,g⟩⟩
    refine ⟨code (c,i,j,u,v),?_⟩
    rw [Index.recover]
    exact ⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩,g⟩
  · rintro ⟨n,⟨⟨⟨⟨⟨a,b⟩,d⟩,e⟩,f⟩,g⟩⟩
    exact ⟨_,_,_,a,b,d,e,⟨_,f⟩,⟨_,g⟩⟩

def query (s : Store) (n : Nat) :=
  let x : Input := read n
  Separates s x.1 x.2.1 x.2.2

theorem queryCE (s : Store) : CE zero (query s) := by
  apply ce_iff.mpr
  apply (project (q := fun n t => verify (read n) s (read t) = true)
    (basic ((verifyP s).comp (P.self.fst.decode.mk P.self.snd.decode)))).congr
  exact fun _ => (verified _ _).symm

end TLCA18.Tagged
