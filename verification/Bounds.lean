import Waves

/-! Quantifiers in these definitions range over natural numbers. The
primitive recursive matrix is uniform also in the input number. -/
namespace TLCA18.Index
open Interaction T Classification Levels

abbrev Three := Nat × Nat × Nat
def Normal₂ (S : Nat → Prop) := ∃ f : Nat → Complexity.Matrix,
    P (fun z : Three => f z.1 z.2.1 z.2.2) ∧ ∀ e, S e ↔ Complexity.Total (f e)

def Normal₃ (S : Nat → Prop) := ∃ f : Nat → Input,
    MatrixPR f ∧ ∀ e, S e ↔ TrueRows (f e)

variable {S U : Nat → Prop}

theorem Normal₂.lift (a : Normal₂ S) : Normal₃ S := by
  obtain ⟨f,h,k⟩ := a
  refine ⟨fun n i j _ => f n i j, h.comp (P.self.fst.mk (P.self.snd.fst.mk P.self.snd.snd.fst)),?_⟩
  exact fun e => by simp [k,Complexity.Total,TrueRows]

theorem Normal₂.and (a : Normal₂ S) (b : Normal₂ U) :
    Normal₂ (fun n => S n ∧ U n) := by
  obtain ⟨f,h,k⟩ := a
  obtain ⟨g,r,d⟩ := b
  refine ⟨fun n i j => f n i (L j) && g n i (R j),?_,?_⟩
  · exact (h.comp (P.self.fst.mk (P.self.snd.fst.mk P.self.snd.snd.leftN))).conj
      (r.comp (P.self.fst.mk (P.self.snd.fst.mk P.self.snd.snd.rightN)))
  · intro n
    simp only [k,d]
    constructor
    · rintro ⟨u,v⟩ i
      obtain ⟨x,c⟩ := u i
      obtain ⟨y,t⟩ := v i
      exact ⟨pair x y,by simp [c,t]⟩
    · intro w
      constructor
      · intro i
        obtain ⟨x,m⟩ := w i
        exact ⟨_,(Bool.and_eq_true_iff.mp m).1⟩
      · intro i
        obtain ⟨x,m⟩ := w i
        exact ⟨_,(Bool.and_eq_true_iff.mp m).2⟩

theorem Normal₃.and (a : Normal₃ S) (b : Normal₃ U) :
    Normal₃ (fun n => S n ∧ U n) := by
  obtain ⟨f,h,k⟩ := a
  obtain ⟨g,r,d⟩ := b
  refine ⟨fun n i j z => f n i (L j) z && g n i (R j) z,?_,?_⟩
  · unfold MatrixPR; numeric [h.applyAt,r.applyAt]
  · intro n
    simp only [k,d]
    constructor
    · rintro ⟨u,v⟩ i
      obtain ⟨x,c⟩ := u i
      obtain ⟨y,t⟩ := v i
      exact ⟨pair x y,fun z => by simp [c,t]⟩
    · intro w
      constructor
      · intro i
        obtain ⟨x,m⟩ := w i
        exact ⟨_,fun z => (Bool.and_eq_true_iff.mp (m z)).1⟩
      · intro i
        obtain ⟨x,m⟩ := w i
        exact ⟨_,fun z => (Bool.and_eq_true_iff.mp (m z)).2⟩

theorem returnsBound {f : Stage} (h : Staged f) :
    Normal₂ (fun e => Returns (Lang f e)) :=
  ⟨back f,backP h,fun _ => back_iff.symm⟩

/-- The first component of the witness is a function to apply. The
second gives a successful finite run. Every refutation must fail. -/
def gap (f : Stage) (e : Nat) (p q : T) (w v : Nat) :=
  hit f e ((read (L w) : T) ⬝ p) (R w) && !hit f e ((read (L w) : T) ⬝ q) v

variable {f : Stage} {e : Nat} {p q : T}
theorem gap_iff : (∃ w, ∀ v, gap f e p q w v = true) ↔
    ∃ t : T, Reaches (Lang f e) (t ⬝ p) ∧ ¬ Reaches (Lang f e) (t ⬝ q) := by
  constructor
  · rintro ⟨w,h⟩
    refine ⟨read (L w),hit_iff.mp ⟨R w,(Bool.and_eq_true_iff.mp (h 0)).1⟩,?_⟩
    intro r
    obtain ⟨v,c⟩ := hit_iff.mpr r
    have k := (Bool.and_eq_true_iff.mp (h v)).2
    simp [c] at k
  · rintro ⟨t,h,u⟩
    obtain ⟨n,k⟩ := hit_iff.mpr h
    refine ⟨pair (code t) n,fun v => ?_⟩
    have bad : hit f e (t ⬝ q) v = false :=
      Bool.eq_false_iff.mpr fun x => u (hit_iff.mp ⟨v,x⟩)
    simp [gap,bad,k]

def compareAt (f : Stage) (e : Nat) (p q : T) (w v : Nat) :=
  !(decide (width p = 0) && decide (width q = 0)) ||
    (if decide (L w = 0) then meetAt p q (R w) else
     if decide (L w = 1) then gap f e p q (R w) v else gap f e q p (R w) v)

theorem compare_iff : (∃ w, ∀ v, compareAt f e p q w v = true) ↔
    (p.Closed → q.Closed → (p ≋ q) ∨
      (∃ t : T, Reaches (Lang f e) (t ⬝ p) ∧ ¬ Reaches (Lang f e) (t ⬝ q)) ∨
      (∃ t : T, Reaches (Lang f e) (t ⬝ q) ∧ ¬ Reaches (Lang f e) (t ⬝ p))) := by
  rw [← meet_iff,← gap_iff,← gap_iff]
  constructor
  · rintro ⟨w,h⟩ a b
    have c := Nat.eq_zero_of_le_zero (Universal.width_le a)
    have d := Nat.eq_zero_of_le_zero (Universal.width_le b)
    simp [compareAt,c,d] at h
    by_cases l : L w = 0
    · exact .inl ⟨R w,by simpa [l] using h 0⟩
    by_cases i : L w = 1
    · exact .inr (.inl ⟨R w,fun v => by simpa [l,i] using h v⟩)
    · exact .inr (.inr ⟨R w,fun v => by simpa [l,i] using h v⟩)
  · intro h
    by_cases a : width p = 0
    · by_cases b : width q = 0
      · rcases h (scope_width (Nat.le_of_eq a)) (scope_width (Nat.le_of_eq b)) with ⟨n,g⟩|⟨n,g⟩|⟨n,g⟩
        · exact ⟨pair 0 n,fun _ => by simp [compareAt,g]⟩
        · exact ⟨pair 1 n,fun v => by simp [compareAt,g]⟩
        · exact ⟨pair 2 n,fun v => by simp [compareAt,g]⟩
      · exact ⟨0,fun _ => by simp [compareAt,b]⟩
    · exact ⟨0,fun _ => by simp [compareAt,a]⟩

variable {α : Type} [Enc α]
theorem Staged.gapAt (h : Staged f) {i w v : α → Nat} {p q : α → T}
    (a : P i) (b : P p) (c : P q) (d : P w) (r : P v) :
    P (fun x => gap f (i x) (p x) (q x) (w x) (v x)) :=
  (h.hitAt a (d.leftN.decode.app b) d.rightN).conj (h.hitAt a (d.leftN.decode.app c) r).neg

theorem meetP {w : α → Nat} {a b : α → T} (r : P a) (s : P b) (u : P w) :
    P (fun x => meetAt (a x) (b x) (w x)) := by
  unfold meetAt
  apply P.any (r.waveN u.leftN)
  exact P.self.snd.mem ((s.waveN u.rightN).comp P.self.fst)

set_option maxHeartbeats 700000 in
theorem compares (h : Staged f) :
    P (fun z : Nat × T × T × Nat × Nat =>
      compareAt f z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  unfold compareAt
  numeric [P.widthN,meetP,h.gapAt]

def separateAt (f : Stage) (e d w v : Nat) :=
  compareAt f e (read (L d)) (read (R d)) w v

theorem separatePR (h : Staged f) : MatrixPR (separateAt f) :=
  (compares h).comp (P.self.fst.mk (P.self.snd.fst.leftN.decode.mk
    (P.self.snd.fst.rightN.decode.mk P.self.snd.snd)))

end TLCA18.Index
