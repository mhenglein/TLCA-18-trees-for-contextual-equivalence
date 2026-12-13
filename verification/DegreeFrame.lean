import DegreeLink

/-! A single decidable parameter. The unbounded proof search takes
place by reducing the clock in a frame, outside the membership test. -/
namespace TLCA18.Degree
open Interaction T Index Complexity

def seen (m : Bank) (p q : T) (k : Nat) :=
  (List.range (k+1)).any fun n => check m p q (read n)

def flag (m : Bank) : T → Bool
  | .app (.app (.app (.app (.var _) (.var _)) c) p) q =>
    decide (c = clock (ticks c)) && seen m p q (ticks c)
  | _ => false

def test (m : Bank) (z : T) :=
  splitT z (fun _ => false) (fun _ => false) fun z q =>
  splitT z (fun _ => false) (fun _ => false) fun z p =>
  splitT z (fun _ => false) (fun _ => false) fun z c =>
  splitT z (fun _ => false) (fun _ => false) fun a b =>
  splitT a (fun _ =>
    splitT b (fun _ => decide (c = clock (ticks c)) && seen m p q (ticks c))
      (fun _ => false) (fun _ _ => false)) (fun _ => false) (fun _ _ => false)

theorem flag_eq (m : Bank) : flag m = test m := by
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

theorem flagP (m : Bank) : P (flag m) := by
  have s {α : Type} [Enc α] {p q : α → T} {n : α → Nat} (x : P p) (y : P q) (k : P n) :
      P (fun z => seen m (p z) (q z) (n z)) := by
    apply P.any (k.plus (P.const 1)).range
    exact (checkP m).comp ((x.comp P.self.fst).mk ((y.comp P.self.fst).mk P.self.snd.decode))
  rw [flag_eq]
  unfold test
  numeric [P.clockN,P.ticksN,s]

def target (m : Bank) (p : T) := flag m p = true
abbrev Answer (m : Bank) := SA (target m)
abbrev Agree (m : Bank) := NamedEquiv (Answer m)

variable {m : Bank} {n i j k : Nat} {p q r t u v : T}

theorem unpack (h : target m t) : ∃ i j k p q, t = Levels.frame i j k p q ∧ D m p q := by
  unfold target flag at h
  split at h
  · rename_i i j c p q
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,_,v⟩ := List.any_eq_true.mp b
    exact ⟨i,j,ticks c,p,q,by rw [Levels.frame,← of_decide_eq_true a],_,v⟩
  · contradiction

theorem hit : Reaches (target m) (Levels.frame i j k p q) ↔ D m p q := by
  constructor
  · rintro ⟨_,r,h⟩
    obtain ⟨_,_,_,rfl,x,y⟩ := Levels.reduce r
    simp only [target,flag,Levels.frame,readTicks,decide_eq_true_eq,Bool.and_eq_true,
      seen,List.any_eq_true] at h
    obtain ⟨_,_,g⟩ := h.2
    exact (D.beta x).1.trans (D.trans ⟨_,g⟩ (D.beta y).2)
  · rintro ⟨l,d⟩
    have r := advance (Nat.le_max_left k (code l))
    refine ⟨_,((r.right (T.var i ⬝ T.var j)).left p).left q,?_⟩
    simp only [target,flag,readTicks,seen,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
    exact ⟨trivial,code l,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_max_right _ _)),by simpa⟩

theorem returns (m) : Classification.Returns (target m) := by
  intro p q h d
  obtain ⟨_,_,_,_,_,rfl,g⟩ := unpack h
  obtain ⟨_,_,_,rfl,x,y⟩ := Levels.reduce d
  exact hit.mpr ((D.beta x).2.trans (g.trans (D.beta y).1))

theorem invariant (d : Red p q) : Answer m p ↔ Answer m q := Classification.Returns.stable (returns m) d

theorem noClosed (h : target m p) : ¬ p.Closed := by
  obtain ⟨_,_,_,_,_,rfl,_⟩ := unpack h
  exact fun c => Nat.not_lt_zero _ c.1.1.1.1

theorem closedAnswer (c : p.Closed) : Answer m p ↔ Root p := by
  constructor
  · rintro ⟨_,d,v⟩
    cases v with
    | root h => exact (root_red d).mpr h
    | app _ x => exact (noClosed x (d.closed c).2).elim
  · exact fun z => ⟨_,.refl,.root z⟩

theorem Link.pass (l : Link m i j p q) (h : target m p) : Reaches (target m) q := by
  obtain ⟨_,_,_,_,_,rfl,d⟩ := unpack h
  obtain ⟨_,_,rfl,s,b⟩ := l.parts ⟨_,.refl,.inl (.app (.app (.app (.app (.var _)))))⟩
  obtain ⟨_,_,rfl,s,u⟩ := s.parts ⟨_,.refl,.inl (.app (.app (.app (.var _))))⟩
  obtain ⟨_,_,rfl,s,c⟩ := s.parts ⟨_,.refl,.inl (.app (.app (.var _)))⟩
  rw [c.clock,s.rigid (.app (.var _) (.var _) (.var _))]
  exact hit.mpr (u.connected.symm.trans (d.trans b.connected))

theorem connected (h : Agree m p q) : D m p q := by
  have y := (named_equiv (.active (target m))).mp h
  let tag := T.var 0 ⬝ T.var 0 ⬝ clock 0 ⬝ p
  have r := y (Context.right loop (.right tag .hole))
  change SA (target m) (loop ⬝ (tag ⬝ p.ren id)) ↔
    SA (target m) (loop ⬝ (tag ⬝ q.ren id)) at r
  rw [ren_id,ren_id,channel,channel] at r
  exact (hit (i := 0) (j := 0) (k := 0)).mp (r.mp
    ((hit (i := 0) (j := 0) (k := 0)).mpr (D.refl p)))

end TLCA18.Degree
