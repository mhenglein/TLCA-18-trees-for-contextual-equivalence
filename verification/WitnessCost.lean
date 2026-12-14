import WitnessTests

/-! All hypothetical transcripts are c.e. relative to H, even for
machines whose proposed reductions are partial or wrong. -/
namespace TLCA18.Witness
open Index Oracle Divergent

variable {α : Type} [Enc α] {p z r m : α → Nat} {a w : α → Word} {e : α → Ticket}
  {c : α → Box}

def tape (a l : Word) :=
  (List.range l.length).map fun i =>
    if decide (L i = 0) then lookup l (R i)
    else if decide (L (R i) = 0) then code (nonempty a (R (R i)))
    else code (decide (R (R i) ∈ a))

theorem tapeP (h : P a) (v : P w) : P (fun x => tape (a x) (w x)) := by
  unfold tape
  apply P.map (lengthP v).range
  exact (P.self.snd.leftN.test (P.const 0)).select
    (lookupP (v.comp P.self.fst) P.self.snd.rightN)
    ((P.self.snd.rightN.leftN.test (P.const 0)).select
      (nonemptyP (h.comp P.self.fst) P.self.snd.rightN.rightN).encode
      (P.self.snd.rightN.rightN.mem (h.comp P.self.fst)).encode)

theorem tape_iff (a k) :
    tape a (prefixOf first k) = prefixOf (bundle (points a)) k := by
  simp only [tape,length_prefix]
  apply List.map_congr_left
  intro i d
  have r := Nat.lt_of_le_of_lt (History.snd_le i) (List.mem_range.mp d)
  have b : nonempty a (R (R i)) = Degree.bit (dom (points a) (R (R i))) :=
    Bool.eq_iff_iff.mpr ((nonempty_iff _ _).trans (Degree.bit_true _).symm)
  have g : decide (R (R i) ∈ a) = Degree.bit (points a (R (R i))) :=
    Bool.eq_iff_iff.mpr (by simp [Degree.bit_true,points])
  by_cases h : L i = 0
  · simp only [bundle,plus,h,decide_true,ite_true]
    exact lookup_prefix (B := first) r
  by_cases f : L (R i) = 0 <;> simp [bundle,plus,h,f,b,g]

theorem runCost (u : P p) (v : P z) (b : P w) : Semi first (fun x => Runs (p x) (z x) (w x)) :=
  project (q := fun x t => sim (p x) (pair (z x) (code (w x))) t = 2)
    ((basic ((programs.simulate (u.comp P.self.fst)
        ((v.pairing b.encode).comp P.self.fst) P.self.snd).test (P.const 2))).congr
      (by simp; intros; rfl))

theorem saysCost (b : P m) (h : P a) (u : P p) (v : P z) :
    Semi first (fun x => Says (m x) (points (a x)) (p x) (z x)) := by
  let q := fun (x : α) t => ∃ k, k ≤ m x ∧
    sim (p x) (pair (z x) (code (prefixOf (bundle (points (a x))) k))) t = 2
  let f := fun y : (α × Nat) × Word =>
    decide (y.2.length - m y.1.1 = 0) &&
      decide (sim (p y.1.1) (pair (z y.1.1) (code (tape (a y.1.1) y.2))) y.1.2 = 2)
  have d : P f := (((lengthP P.self.snd).minus (b.comp P.self.fst.fst)).test (P.const 0)).conj
    ((programs.simulate (u.comp P.self.fst.fst) ((v.comp P.self.fst.fst).pairing
      (tapeP (h.comp P.self.fst.fst) P.self.snd).encode) P.self.fst.snd).test (P.const 2))
  have g : Semi first (fun y : α × Nat => q y.1 y.2) :=
    finiteTest d (by simp [q,f,tape_iff,Nat.sub_eq_zero_iff_le])
  apply (project (q := q) g).congr
  intro x
  exact ⟨fun ⟨t,k,a,c⟩ => ⟨k,a,t,c⟩,fun ⟨k,a,t,c⟩ => ⟨t,k,a,c⟩⟩

theorem seedCost (u : P e) (b : P m) (h : P a) (v : P r) (l : P w) :
    Semi first (fun x => Seed (e x) (m x) (points (a x)) (r x) (w x)) := by
  apply Semi.and (runCost u.snd.snd.snd.snd.snd v l)
  apply bounded (q := fun x i =>
    (lookup (w x) i = 1 ∧ ∃ j, Says (m x) (points (a x)) (yes (e x)) (pair i j)) ∨
    (lookup (w x) i = 0 ∧ Says (m x) (points (a x)) (empty (e x)) i)) (lengthP l)
  have g (k : Nat) : Semi first (fun y : α × Nat => lookup (w y.1) y.2 = k) :=
    (basic ((lookupP (l.comp P.self.fst) P.self.snd).test (P.const k))).congr (by simp)
  have y := project (q := fun (x : α × Nat) j =>
    Says (m x.1) (points (a x.1)) (yes (e x.1)) (pair x.2 j))
    (saysCost (b.comp P.self.fst.fst) (h.comp P.self.fst.fst)
      (u.snd.snd.fst.comp P.self.fst.fst) (P.self.fst.snd.pairing P.self.snd))
  exact ((g 1).and y).or ((g 0).and
    (saysCost (b.comp P.self.fst) (h.comp P.self.fst)
      (u.snd.snd.snd.snd.fst.comp P.self.fst) P.self.snd))

theorem initialCost {x : α → StartData} (u : P e) (v : P r) (b : P c) (h : P x) :
    Semi first (fun y => initial (e y) (r y) (c y) (x y)) := by
  have g := seedCost u h.fst.fst (setRowP h.fst.snd v (P.const [])) v h.snd
  simp only [points_setRow,points_nil] at g
  exact (goodCheck h.fst).semi.and ((offCheck v b h.fst).semi.and g)

theorem hitCost (u : P e) (v : P r) (b : P c) (h : P a) (k : P z) :
    Semi first (fun y => hit (e y) (r y) (c y) (a y) (z y)) := by
  have g := saysCost b.fst (setRowP b.snd v h) u.snd.snd.fst k
  simp only [points_setRow] at g
  exact g

theorem negativeCost (u : P e) (v : P r) (b : P c) (h : P a) (k : P z) :
    Semi first (fun y => Negative (e y) (c y).1
      (put (points (c y).2) (r y) (points (a y))) (z y)) := by
  have g := (saysCost b.fst (setRowP b.snd v h) u.snd.snd.snd.fst k).or
    (saysCost b.fst (setRowP b.snd v h) u.snd.snd.snd.snd.fst k.leftN)
  simp only [points_setRow] at g
  exact g

theorem cycleCost {x : α → CycleData} (u : P e) (v : P r) (b : P c) (h : P x) :
    Semi first (fun y => cycle (e y) (r y) (c y) (x y)) := by
  have c₀ := h.fst
  have x₀ := h.snd.fst
  have x₁ := h.snd.snd.fst
  have x₂ := h.snd.snd.snd.fst
  have n := h.snd.snd.snd.snd
  exact (goodCheck c₀).semi.and ((offCheck v b c₀).semi.and
    ((smallCheck c₀.fst x₀).semi.and ((smallCheck c₀.fst x₁).semi.and
    ((smallCheck c₀.fst x₂).semi.and ((middleCheck x₀ x₁ x₂).semi.and
    ((hitCost u v c₀ x₀ n).and ((negativeCost u v c₀ x₁ n).and (hitCost u v c₀ x₂ n))))))))

theorem trialCost {x : α → TestData} (u : P e) (v : P r) (l : P w) (b : P c) (h : P x) :
    Semi first (fun y => trial (e y) (r y) (w y) (c y) (x y)) := by
  have a := h.snd.fst
  have nz : Semi first (fun y => (x y).2.1 ≠ []) :=
    (basic (a.test (P.const [])).neg).congr (by simp)
  exact (goodCheck h.fst).semi.and ((offCheck v b h.fst).semi.and
    ((smallCheck h.fst.fst a).semi.and ((freshCheck b.fst a).semi.and
    (nz.and ((gainCheck l h.snd.snd).semi.and (hitCost u v h.fst a h.snd.snd))))))

end TLCA18.Witness
