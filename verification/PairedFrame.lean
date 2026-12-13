import PairedList

/-! A variable index stores the required unreduced target. The comparison
is directional. No closure of the parameter under reduction is needed. -/
namespace TLCA18.Paired
open Interaction T Index Spectrum Oracle Complexity Levels Labels

variable {f : Grid} {p q r t u v : T} {i j k : Nat} {A : Pred}

/-- At level n the first n rows must all have witnesses. -/
def levels (f : Grid) (n i s : Nat) :=
  (List.range n).all fun j => (List.range (s+1)).any fun k => f i j k

def allRows (f : Grid) (i : Nat) := Total (f i)

theorem levelsPR (h : rowPR f) : rowPR (levels f) := by
  unfold rowPR levels
  numeric [h.readAt]

theorem passes : permits (levels f) i j ↔ ∀ z, z < i → ∃ n, f j z n = true := by
  simp only [permits,levels,List.all_eq_true,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,w⟩ z l
    obtain ⟨_,_,u⟩ := w z l
    exact ⟨_,u⟩
  · intro d
    cases i with
    | zero => exact ⟨0,fun _ l => (Nat.not_lt_zero _ l).elim⟩
    | succ a =>
      obtain ⟨m,w⟩ := Levels.bound (i := a) (P := fun z n => f j z n = true)
        (fun z l => d z (Nat.lt_succ_of_le l))
      exact ⟨m,fun r l => w r (Nat.le_of_lt_succ l)⟩

theorem cutoff (f : Grid) (b : Nat) :
    ∃ n, ∀ j, j < b → permits (levels f) n j → allRows f j := by
  induction b with
  | zero => exact ⟨0,fun _ l => (Nat.not_lt_zero _ l).elim⟩
  | succ b ih =>
    obtain ⟨m,d⟩ := ih
    by_cases h : allRows f b
    · refine ⟨m,fun j l t => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|g
      · exact h
      · exact d _ g t
    · have w : ∃ r, ¬ ∃ s, f b r s = true :=
        Classical.byContradiction fun a => h fun r => Classical.byContradiction fun e => a ⟨r,e⟩
      obtain ⟨r,v⟩ := w
      refine ⟨max (r+1) m,fun j l t => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl|g
      · exact (v (passes.mp t r (by omega))).elim
      · exact d j g (passes.mpr (fun z c => passes.mp t z (by omega)))

def check (f : Grid) : T → Bool
  | .app (.app (.app (.app (.var i) (.var j)) c) _) q =>
    decide (c = clock (ticks c)) && decide ((read j,q) ∈ table (levels f) i (ticks c))
  | _ => false

def inspect (f : Grid) (z : T) :=
  splitT z (fun _ => false) (fun _ => false) fun z q =>
  splitT z (fun _ => false) (fun _ => false) fun z _ =>
  splitT z (fun _ => false) (fun _ => false) fun z c =>
  splitT z (fun _ => false) (fun _ => false) fun a b =>
  splitT a (fun i =>
    splitT b (fun j => decide (c = clock (ticks c)) &&
      decide ((read j,q) ∈ table (levels f) i (ticks c)))
      (fun _ => false) (fun _ _ => false)) (fun _ => false) (fun _ _ => false)

theorem check_eq (f : Grid) : check f = inspect f := by
  funext z
  cases z with
  | app u _ =>
    cases u with
    | app u _ =>
      cases u with
      | app u _ =>
        cases u with
        | app a b => cases a <;> cases b <;> rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem checkP (h : rowPR f) : P (check f) := by
  have entry {α : Type} [Enc α] {i k : α → Nat} (a : P i) (b : P k) :
      P (fun z => table (levels f) (i z) (k z)) := (tableP (levelsPR h)).comp (a.mk b)
  rw [check_eq]
  unfold inspect
  numeric [P.clockN,P.ticksN,entry]

def Target (f : Grid) (t : T) := check f t = true

theorem parse (h : Target f t) :
    ∃ i j k p q, t = frame i j k p q ∧ (read j,q) ∈ table (levels f) i k := by
  unfold Target check at h
  split at h
  · obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨_,_,_,_,_,by rw [frame,← of_decide_eq_true a],of_decide_eq_true b⟩
  · contradiction

theorem readFrame : Reaches (Target f) (frame i j k p q) ↔
    ToTarget (permits (levels f) i) (read j) q := by
  constructor
  · rintro ⟨_,a,b⟩
    obtain ⟨_,_,_,rfl,_,g⟩ := Levels.reduce a
    simp [Target,check,frame,readTicks] at b
    exact ⟨_,g,correct b⟩
  · rintro ⟨_,a,c⟩
    obtain ⟨s,z⟩ := listedMatch c
    have r := advance (Nat.le_max_left k s)
    exact ⟨_,Red.app (Red.app (r.right _) (show Red p p from .refl)) a,
      by simpa [Target,check,frame,readTicks] using persist z (Nat.le_max_right k s)⟩

theorem side (e : Match A (p ⬝ q) u) (a : p ≠ loop) :
    ∃ v w, u = v ⬝ w ∧ Match A p v ∧ Match A q w := by
  cases e with
  | app h k => exact ⟨_,_,rfl,h,k⟩
  | swap => exact (a rfl).elim

theorem sameClock (e : Match A (clock k) q) : q = clock k := by
  induction k generalizing q with
  | zero =>
    change Match _ (beastBody ⬝ beastBody) q at e
    have a : Normal beastBody := .lam (.lam (.app (.var _) (.var _) (.var _)))
    obtain ⟨_,_,rfl,l,r⟩ := side e (by intro h; cases h)
    rw [l.rigid a,r.rigid a]; rfl
  | succ k ih =>
    change Match _ (lam (clock k)) q at e
    cases e with | lam h => exact congrArg T.lam (ih h)

theorem transport (a : Target f p) (h : Match (allRows f) p q) :
    Reaches (Target f) q := by
  obtain ⟨i,j,k,_,_,rfl,z⟩ := parse a
  obtain ⟨_,_,rfl,s,b⟩ := side h (by intro e; cases e)
  obtain ⟨_,_,rfl,s,_⟩ := side s (by intro e; cases e)
  obtain ⟨_,_,rfl,s,c⟩ := side s (by intro e; cases e)
  rw [sameClock c,s.rigid (.app (.var _) (.var _) (.var _))]
  exact readFrame.mpr ⟨_,.refl,(correct z).trans (b.support fun _ _ d =>
    passes.mpr fun j _ => d j)⟩

theorem carry (h : Match (allRows f) p q) (s : Active (Target f) p) : SA (Target f) q := by
  induction s generalizing q with
  | root r => exact ⟨_,.refl,.root (h.root r)⟩
  | app _ b ih =>
    cases h with
    | app k w =>
      obtain ⟨_,e,v⟩ := ih k
      obtain ⟨_,d,t⟩ := transport b w
      exact ⟨_,e.app d,.app v t⟩
    | @swap i j _ _ =>
      obtain ⟨_,_,_,_,_,e,_⟩ := parse b
      cases i <;> cases e

theorem agrees (h : ToTarget (allRows f) p q) (C : Context)
    (s : SA (Target f) (C.fill p id)) : SA (Target f) (C.fill q id) := by
  obtain ⟨_,a,b⟩ := h
  obtain ⟨_,e,v⟩ := s
  obtain ⟨_,z,g⟩ := (b.fill C id).red e
  obtain ⟨_,w,r⟩ := carry g v
  exact ⟨_,(C.red id a).trans (z.trans w),r⟩

theorem forceTarget (h : Below (SA (Target f)) p q) : ToTarget (allRows f) p q := by
  obtain ⟨n,s⟩ := cutoff f (Finite.nodes p)
  let tag := T.var n ⬝ T.var (code p) ⬝ clock 0 ⬝ ident
  have r := h (Context.right loop (.right tag .hole))
  change SA (Target f) (loop ⬝ (tag ⬝ p.ren id)) →
    SA (Target f) (loop ⬝ (tag ⬝ q.ren id)) at r
  rw [ren_id,ren_id,channel,channel] at r
  have u : Reaches (Target f) (frame n (code p) 0 ident p) := by
    rw [readFrame,Index.recover]; exact ⟨_,.refl,.refl _⟩
  obtain ⟨_,d,e⟩ := readFrame.mp (show Reaches (Target f) (frame n (code p) 0 ident q) from r u)
  rw [Index.recover] at e
  exact ⟨_,d,e.support s⟩

theorem characterized (f : Grid) (p q) :
    relation (check f) p q ↔ ToTarget (allRows f) p q ∧ ToTarget (allRows f) q p := by
  apply (named_equiv (.active (Target f))).trans
  change EquivAt (SA (Target f)) p q ↔ _
  exact ⟨fun h => ⟨forceTarget (fun C => (h C).mp),forceTarget (fun C => (h C).mpr)⟩,
    fun ⟨a,b⟩ C => ⟨agrees a C,agrees b C⟩⟩

end TLCA18.Paired
