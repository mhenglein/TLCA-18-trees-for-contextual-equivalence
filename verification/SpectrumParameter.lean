import SpectrumCodes

/-! The argument set is a primitive recursive test on a clocked open
frame. Activity uses a finite list of arguments, hence a finite maximum
of their requested levels. -/
namespace TLCA18.Spectrum
open Interaction T Index Labels Levels Complexity

def flag (f : Grid) : T → Bool
  | .app (.app (.app (.app (.var i) (.var _)) c) p) q =>
    decide (c = clock (ticks c)) && decide ((p,q) ∈ listing f i (ticks c))
  | _ => false

def test (f : Grid) (z : T) :=
  splitT z (fun _ => false) (fun _ => false) fun z q =>
  splitT z (fun _ => false) (fun _ => false) fun z p =>
  splitT z (fun _ => false) (fun _ => false) fun z c =>
  splitT z (fun _ => false) (fun _ => false) fun a b =>
  splitT a (fun i =>
    splitT b (fun _ => decide (c = clock (ticks c)) && decide ((p,q) ∈ listing f i (ticks c)))
      (fun _ => false) (fun _ _ => false)) (fun _ => false) (fun _ _ => false)

theorem flag_eq (f : Grid) : flag f = test f := by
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

theorem flagP {f} (h : rowPR f) : P (flag f) := by
  have entry {α : Type} [Enc α] {i k : α → Nat} (a : P i) (b : P k) :
      P (fun z => listing f (i z) (k z)) := (listingP h).comp (a.mk b)
  rw [flag_eq]
  unfold test
  numeric [P.clockN,P.ticksN,entry]

def parameter (f : Grid) (t : T) := flag f t = true

variable {f : Grid} {n m i j k : Nat} {p q r t u v : T}

theorem unpack (h : parameter f t) :
    ∃ i j k p q, t = frame i j k p q ∧ (p,q) ∈ listing f i k := by
  unfold parameter flag at h
  split at h
  · rename_i i j c p q
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨i,j,ticks c,p,q,by rw [frame,← of_decide_eq_true a],of_decide_eq_true b⟩
  · contradiction

theorem frame_hit : Reaches (parameter f) (frame i j k p q) ↔ Rel f i p q := by
  constructor
  · rintro ⟨_,a,b⟩
    obtain ⟨_,_,_,rfl,d,g⟩ := Levels.reduce a
    simp [parameter,flag,frame,readTicks] at b
    exact ⟨_,_,d,g,reads b⟩
  · rintro ⟨_,_,a,b,c⟩
    obtain ⟨s,z⟩ := listed c
    have r := advance (Nat.le_max_left k s)
    exact ⟨_,Red.app (Red.app (r.right _) a) b,
      by simpa [parameter,flag,frame,readTicks] using later z (Nat.le_max_right k s)⟩

def Bounded (f : Grid) (n : Nat) (t : T) :=
  ∃ i, i ≤ n ∧ ∃ j k p q, t = frame i j k p q ∧ Rel f i p q

theorem bounded (h : Active (parameter f) p) : ∃ n, Active (Bounded f n) p := by
  have more {i m u} (a : Active (Bounded f i) u) (l : i ≤ m) : Active (Bounded f m) u := by
    induction a with
    | root r => exact .root r
    | app _ b ih =>
      obtain ⟨j,y,z⟩ := b
      exact .app ih ⟨j,Nat.le_trans y l,z⟩
  induction h with
  | root r => exact ⟨0,.root r⟩
  | app _ x ih =>
    obtain ⟨n,a⟩ := ih
    obtain ⟨i,_,_,_,_,rfl,d⟩ := unpack x
    exact ⟨max n i,.app (more a (Nat.le_max_left _ _))
      ⟨i,Nat.le_max_right _ _,_,_,_,_,rfl,.link (reads d)⟩⟩

theorem forward (h : Bounded f n p) (z : Red p q) : Bounded f n q := by
  obtain ⟨i,b,_,_,_,_,rfl,g⟩ := h
  obtain ⟨_,_,_,rfl,a,k⟩ := Levels.reduce z
  exact ⟨i,b,_,_,_,_,rfl,(Rel.beta a).symm.trans (g.trans (.beta k))⟩

theorem side (e : Linked f n (p ⬝ q) u) (a : p ≠ loop) :
    ∃ v w, u = v ⬝ w ∧ Linked f n p v ∧ Linked f n q w := by
  cases e with
  | app h k => exact ⟨_,_,rfl,h,k⟩
  | mark => exact (a rfl).elim

theorem sameClock (e : Linked f n (clock k) q) : q = clock k := by
  induction k generalizing q with
  | zero =>
    change Linked _ _ (beastBody ⬝ beastBody) q at e
    have a : Normal beastBody := .lam (.lam (.app (.var _) (.var _) (.var _)))
    obtain ⟨_,_,rfl,l,r⟩ := side e (by intro h; cases h)
    rw [rigid l a,rigid r a]; rfl
  | succ k ih =>
    change Linked _ _ (lam (clock k)) q at e
    cases e with | lam h => exact congrArg T.lam (ih h)

theorem transport (a : Bounded f n p) (h : Linked f n p q) : Bounded f n q := by
  obtain ⟨i,d,j,k,_,_,rfl,z⟩ := a
  obtain ⟨_,_,rfl,s,b⟩ := side h (by intro e; cases e)
  obtain ⟨_,_,rfl,s,u⟩ := side s (by intro e; cases e)
  obtain ⟨_,_,rfl,s,c⟩ := side s (by intro e; cases e)
  rw [sameClock c,rigid s (.app (.var _) (.var _) (.var _))]
  exact ⟨i,d,j,k,_,_,rfl,(Rel.link (restrict d u)).symm.trans
    (z.trans (.link (restrict d b)))⟩

theorem moveActive (a : Active (Bounded f n) p) (l : Linked f n p q) :
    Active (Bounded f n) q := by
  induction a generalizing q with
  | root r => exact .root (l.root (safe _ _) (safe _ _) r)
  | app _ b ih =>
    cases l with
    | app k w => exact .app (ih k) (transport b w)
    | mark _ _ x _ =>
      obtain ⟨i,rfl,_⟩ := x
      obtain ⟨_,_,_,_,_,_,e,_⟩ := b
      cases i <;> cases e

theorem release (a : Active (Bounded f n) p) : SA (parameter f) p := by
  induction a with
  | root r => exact ⟨_,.refl,.root r⟩
  | app _ b ih =>
    obtain ⟨_,_,j,k,_,_,rfl,h⟩ := b
    obtain ⟨_,e,v⟩ := ih
    obtain ⟨_,d,t⟩ := (frame_hit (j := j) (k := k)).mpr h
    exact ⟨_,e.app d,.app v t⟩

theorem carries (a : Limit f p q) (s : SA (parameter f) p) : SA (parameter f) q := by
  obtain ⟨_,e,w⟩ := s
  obtain ⟨n,d⟩ := bounded w
  obtain ⟨_,_,u,v,l⟩ := a n
  obtain ⟨_,b,c⟩ := e.join u
  obtain ⟨_,g,h⟩ := l.red (safe _ _) (safe _ _) c
  obtain ⟨_,y,z⟩ := release (moveActive (d.preserve forward b) h)
  exact ⟨_,v.trans (g.trans y),z⟩

theorem characterize (f : Grid) (p q) :
    NamedEquiv (SA (parameter f)) p q ↔ Limit f p q := by
  apply (named_equiv (.active (parameter f))).trans
  change EquivAt (SA (parameter f)) p q ↔ _
  constructor
  · intro h i
    let tag := T.var i ⬝ T.var 0 ⬝ clock 0 ⬝ p
    have r := h (Context.right loop (.right tag .hole))
    change SA (parameter f) (loop ⬝ (tag ⬝ p.ren id)) ↔
      SA (parameter f) (loop ⬝ (tag ⬝ q.ren id)) at r
    rw [ren_id,ren_id,channel,channel] at r
    exact (frame_hit (j := 0) (k := 0)).mp (r.mp ((frame_hit (i := i) (j := 0) (k := 0)).mpr (Rel.refl p)))
  · intro h C
    exact ⟨carries (fun n => (h n).context C),carries (fun n => ((h n).context C).symm)⟩

end TLCA18.Spectrum
