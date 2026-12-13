import HitShows

/-! A finite path bounds the row of a separating exposure, with
no bound at all on its position inside that row. -/
namespace TLCA18.Hits
open Interaction T Index Ber Degree Series Ribbon
open Tagged (Marker Clean)
variable {s : Store} {b : Twin (system s)} {i j k e g n : Nat} {p q r t u v : T}
open Oracle
open Tagged (opposite)
variable {l : Path}

def Group (s : Store) (g : Nat) (p : T) := ∃ i, R i = g ∧ Shows s i p

structure Track (s : Store) (k : Nat) (p q : T) : Prop where
  groups : ∀ g, Group s g p ↔ Group s g q
  pivot : ¬ (Answer s p ↔ Answer s q) → ∃ g, L g < k ∧ Group s g p

namespace Track

theorem same (p : T) : Track s k p p :=
  ⟨fun _ => Iff.rfl,fun h => (h Iff.rfl).elim⟩

theorem trans (x : Track s k p q) (y : Track s k q t) : Track s k p t := by
  refine ⟨fun g => (x.groups g).trans (y.groups g),?_⟩
  intro z
  by_cases b : Answer s p ↔ Answer s q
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


theorem ofMirror (u : Aligned s e b) (d : e < k) (h : Mirror b p q) :
    Track s k p q := by
  have step {b : Twin (system s)} {p q} (w : Aligned s e b) (x : Mirror b p q) g :
      Group s g p → Group s g q := by
    rintro ⟨i,rfl,a⟩
    exact a.move w x
  refine ⟨fun g => ⟨step u h g,step u.flip h.symm g⟩,fun no => ?_⟩
  obtain ⟨i,_,_,a,y,_⟩ := Hits.pivot u h no
  exact ⟨R i,a.symm ▸ d,i,rfl,ofExposed y⟩

theorem onPath (d : acceptsPath (system s) allow p q l = true)
    (f : PathOracle.bound l ≤ k) (c : Nat) : Track s k (plug c p) (plug c q) := by
  induction l generalizing p with
  | nil => cases Series.empty.mp d; exact same _
  | cons u l ih =>
    obtain ⟨rfl,v,z⟩ := Series.more.mp d
    change max (max (a u) (Degree.b u) + 1) (PathOracle.bound l) ≤ k at f
    refine trans ?_ (ih z (by omega))
    rcases edge v with r|r|⟨_,a,w⟩
    · exact ofRed ((Ber.context (read c)).red id r)
    · exact flip (ofRed ((Ber.context (read c)).red id r))
    · exact ofMirror a (by have h := History.fst_le (Degree.a u); omega)
        (w.fill (Ber.context (read c)) id)

end Track

def Reads (s : Store) (V : Pred) := ∀ i j, R i = R j →
    (¬ (Answer s (s.body i) ↔ Answer s (s.body j)) ↔
      opposite i j = true ∧ V (R i))

def Visible (s : Store) (p q : T) (g : Nat) :=
  ∃ c i j, R i = g ∧ R j = g ∧ opposite i j = true ∧
    Shows s i (plug c p) ∧ Shows s j (plug c q)

theorem characterization {V} (u : Reads s V)
    (h : acceptsPath (system s) allow p q l = true) :
    ¬ Hits.EqX (system s) p q ↔ ∃ e, e < PathOracle.bound l ∧
      ∃ k, Visible s p q (pair e k) ∧ V (pair e k) := by
  have a : Hits.EqX (system s) p q ↔ ∀ c, Answer s (plug c p) ↔ Answer s (plug c q) :=
    (named_equiv (.active (Allowed s))).trans Ber.encodedContexts
  rw [a]
  constructor
  · intro bad
    obtain ⟨c,d⟩ := Classical.not_forall.mp bad
    have y := Track.onPath h (Nat.le_refl _) c
    obtain ⟨g,b,x⟩ := y.pivot d
    obtain ⟨j,v,z⟩ := (y.groups _).mp x
    obtain ⟨i,rfl,f⟩ := x
    obtain ⟨a,r⟩ := (u i j v.symm).mp (fun w => d (f.answer.trans (w.trans z.answer.symm)))
    refine ⟨_,b,R (R i),?_⟩
    rw [join]
    exact ⟨⟨c,i,j,rfl,v,a,f,z⟩,r⟩
  · rintro ⟨e,_,k,⟨c,i,j,v,b,a,x,y⟩,z⟩ w
    exact (u i j (v.trans b.symm)).mpr ⟨a,v.symm ▸ z⟩
      (x.answer.symm.trans ((w c).trans y.answer))

end TLCA18.Hits
