import TaggedShows
import TuringParity

/-! At a fixed context, a difference somewhere on the path forces
exposure of a single group at both endpoints. Its two body indices
need not have occurred on the path. The group itself did occur. -/
namespace TLCA18.Tagged
open Interaction T Index Degree Oracle

variable {s : Store} {p q t : T} {g k c : Nat} {e : Edge} {l : Path}

def Group (s : Store) (g : Nat) (p : T) := ∃ i, R i = g ∧ Shows s i p

structure Track (s : Store) (k : Nat) (p q : T) : Prop where
  groups : ∀ g, Group s g p ↔ Group s g q
  pivot : ¬ (AnswerX s.m p ↔ AnswerX s.m q) → ∃ g, g < k ∧ Group s g p

namespace Track

theorem same (p : T) : Track s k p p :=
  ⟨fun _ => Iff.rfl,fun h => (h Iff.rfl).elim⟩

theorem trans (x : Track s k p q) (y : Track s k q t) : Track s k p t := by
  refine ⟨fun g => (x.groups g).trans (y.groups g),?_⟩
  intro z
  by_cases b : AnswerX s.m p ↔ AnswerX s.m q
  · obtain ⟨g,h,u⟩ := y.pivot (fun v => z (b.trans v))
    exact ⟨g,h,(x.groups _).mpr u⟩
  · exact x.pivot b

theorem flip (h : Track s k p q) : Track s k q p := by
  refine ⟨fun g => (h.groups g).symm,?_⟩
  intro n
  obtain ⟨g,v,b⟩ := h.pivot (fun w => n w.symm)
  exact ⟨g,v,(h.groups _).mp b⟩

theorem ofRed (h : Red p q) : Track s k p q := by
  refine ⟨fun g => ?_,fun n => (n (betaX h)).elim⟩
  exact ⟨fun ⟨i,u,v⟩ => ⟨i,u,v.forward h⟩,fun ⟨i,u,v⟩ => ⟨i,u,.back h v⟩⟩

theorem ofLink {i j} (u : R i = R j) (d : R i < k) (h : Link s.m i j p q) :
    Track s k p q := by
  have step {i j p q} (w : R i = R j) (l : Link s.m i j p q) (g) :
      Group s g p → Group s g q := by
    rintro ⟨a,rfl,v⟩
    exact v.move w l
  refine ⟨fun g => ⟨step u h g,step u.symm h.symm g⟩,fun n => ?_⟩
  exact ⟨_,d,i,rfl,ofExposed ((difference u h).mp n).1⟩

theorem onPath (d : cert s.m p q l = true) (f : PathOracle.bound l ≤ k) (c : Nat) :
    Track s k (plug c p) (plug c q) := by
  induction l generalizing p with
  | nil => cases empty.mp d; exact same _
  | cons e l ih =>
    obtain ⟨rfl,v,g,b⟩ := more.mp d
    change max (max (a e) (Degree.b e) + 1) (PathOracle.bound l) ≤ k at f
    refine trans ?_ (ih b (by omega))
    rcases readEdge v with ⟨x,y⟩|r|r
    · have u : Link s.m (a e) (Degree.b e) (src e) (dst e) := by
        rw [x,y]
        exact (Link.mark .refl .refl).wrap _
      have w := (components (L (a e)) (R (a e))).2
      rw [join] at w
      exact ofLink g (by omega) (u.fill (Ber.context (read c)) id)
    · exact ofRed ((Ber.context (read c)).red id r)
    · exact flip (ofRed ((Ber.context (read c)).red id r))

end Track

def opposite (i j : Nat) := !(decide (L i = 0) == decide (L j = 0))

def Reads (s : Store) (F : Pred) :=
  ∀ i j, R i = R j →
    (¬ (AnswerX s.m (s.body i) ↔ AnswerX s.m (s.body j)) ↔
      opposite i j = true ∧ F (R i))

def Separates (s : Store) (p q : T) (z : List Nat) :=
  ∃ c i j, R i = R j ∧ R i < z.length ∧ opposite i j = true ∧ lookup z (R i) = 1 ∧
    Shows s i (plug c p) ∧ Shows s j (plug c q)

theorem characterization {F} (u : Reads s F) (h : cert s.m p q l = true) :
    ¬ EqX s.m p q ↔ Separates s p q (prefixOf F (PathOracle.bound l)) := by
  have a : EqX s.m p q ↔ ∀ c, AnswerX s.m (plug c p) ↔ AnswerX s.m (plug c q) :=
    (named_equiv (.active (parameter s.m))).trans Ber.encodedContexts
  rw [a]
  simp only [Separates,length_prefix]
  constructor
  · intro bad
    obtain ⟨c,d⟩ := Classical.not_forall.mp bad
    have j := Track.onPath h (Nat.le_refl _) c
    obtain ⟨g,b,x⟩ := j.pivot d
    obtain ⟨k,v,y⟩ := (j.groups _).mp x
    obtain ⟨i,rfl,f⟩ := x
    obtain ⟨e,r⟩ := (u i k v.symm).mp (fun w => d (f.answer.trans (w.trans y.answer.symm)))
    exact ⟨c,i,k,v.symm,b,e,by rw [lookup_prefix b,(bit_true _).mpr r]; rfl,f,y⟩
  · rintro ⟨c,i,j,v,b,e,o,x,y⟩ w
    rw [lookup_prefix b] at o
    have yes : F (R i) := (bit_true _).mp (Enc.inj (show code _ = code true from o))
    exact (u i j v).mpr ⟨e,yes⟩ (x.answer.symm.trans ((w c).trans y.answer))

end TLCA18.Tagged
