import WitnessEngine

/-! Primitive recursive checks on the finite search data. -/
namespace TLCA18.Witness
open Index Oracle Divergent

def Testable {α : Type} [Enc α] (Q : α → Prop) :=
  ∃ f : α → Bool, P f ∧ ∀ x, f x = true ↔ Q x

variable {α β : Type} [Enc α] [Enc β] {Q U : α → Prop}
  {r n j m : α → Nat} {l a : α → Word} {c d : α → Box}

theorem verified {f : α → Bool} (a : P f) (e : ∀ x, f x = true ↔ Q x) :
    Testable Q := ⟨f,a,e⟩

theorem Testable.semi {B} (h : Testable Q) : Semi B Q := by
  obtain ⟨_,p,e⟩ := h
  exact (basic p).congr e

theorem Testable.neg (h : Testable Q) : Testable (fun x => ¬ Q x) := by
  obtain ⟨_,p,e⟩ := h
  exact verified p.neg (by simp [← e])

theorem Testable.and (h : Testable Q) (g : Testable U) : Testable (fun x => Q x ∧ U x) := by
  obtain ⟨_,p,e⟩ := h
  obtain ⟨_,b,d⟩ := g
  exact verified (p.conj b) (by simp [e,d])

theorem Testable.imp (h : Testable Q) (g : Testable U) : Testable (fun x => Q x → U x) := by
  obtain ⟨_,p,e⟩ := h
  obtain ⟨_,b,d⟩ := g
  exact verified (p.neg.disj b) (by intro x; simp [← e,← d]; grind)

theorem Testable.iff (h : Testable Q) (g : Testable U) : Testable (fun x => Q x ↔ U x) := by
  obtain ⟨_,p,e⟩ := h
  obtain ⟨_,b,d⟩ := g
  exact verified (p.test b) (by intro x; simp [← e,← d])

theorem allIn {q : α → Nat → Prop} (p : P l)
    (h : Testable (fun z : α × Nat => q z.1 z.2)) :
    Testable (fun x => ∀ j ∈ l x, q x j) := by
  obtain ⟨f,a,e⟩ := h
  exact verified (P.all (f := fun x j => f (x,j)) p a) (by simp [e])

theorem allBelow {q : α → Nat → Prop} (p : P n)
    (h : Testable (fun z : α × Nat => q z.1 z.2)) :
    Testable (fun x => ∀ j, j < n x → q x j) := by
  simpa only [List.mem_range] using allIn (q := q) p.range h

theorem ltCheck (p : P n) (a : P m) : Testable (fun x => n x < m x) :=
  verified (p.mem a.range) (by simp)

theorem leCheck (p : P n) (a : P m) : Testable (fun x => n x ≤ m x) :=
  verified ((p.minus a).test (P.const 0)) (by simp [Nat.sub_eq_zero_iff_le])

theorem memCheck (p : P n) (a : P l) : Testable (fun x => n x ∈ l x) :=
  verified (p.mem a) (by simp)

theorem smallCheck (p : P m) (a : P l) : Testable (fun x => Small (m x) (l x)) :=
  allIn (q := fun x j => j < m x) a (ltCheck P.self.snd (p.comp P.self.fst))

theorem freshCheck (p : P m) (a : P l) : Testable (fun x => Fresh (m x) (l x)) :=
  allIn (q := fun x j => m x ≤ j) a (leCheck (p.comp P.self.fst) P.self.snd)

theorem goodCheck (p : P c) : Testable (fun x => Good (c x)) :=
  allIn (q := fun x j => L j < (c x).1 ∧ R j < (c x).1) p.snd
    ((ltCheck P.self.snd.leftN (p.fst.comp P.self.fst)).and
      (ltCheck P.self.snd.rightN (p.fst.comp P.self.fst)))

theorem middleCheck {b : α → Word} (p : P a) (g : P b) (h : P l) :
    Testable (fun x => Middle (a x) (b x) (l x)) :=
  allIn (q := fun x j => j ∈ l x → j ∈ b x) p
    ((memCheck P.self.snd (h.comp P.self.fst)).imp (memCheck P.self.snd (g.comp P.self.fst)))

theorem colsP (p : P a) (q : P r) : P (fun x => cols (a x) (r x)) := by
  unfold cols
  exact P.map (f := fun _ z => R z)
    (P.filter (f := fun x z => decide (L z = r x)) p (P.self.snd.leftN.test
      (q.comp P.self.fst))) P.self.snd.rightN

theorem setRowP (p : P a) (q : P r) (t : P l) :
    P (fun x => setRow (a x) (r x) (l x)) := by
  unfold setRow
  exact (P.filter (f := fun x z => !(decide (L z = r x))) p
    (P.self.snd.leftN.test (q.comp P.self.fst)).neg).append
    (P.map (f := fun x z => pair (r x) z) t ((q.comp P.self.fst).pairing P.self.snd))

def nonempty (a : Word) (i : Nat) := a.any fun z => decide (L z = i)

theorem nonemptyP (p : P a) (q : P r) : P (fun x => nonempty (a x) (r x)) :=
  P.any (f := fun x z => decide (L z = r x)) p (P.self.snd.leftN.test (q.comp P.self.fst))

theorem nonempty_iff (a i) : nonempty a i = true ↔ dom (points a) i := by
  simp only [nonempty,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨z,d,rfl⟩
    exact ⟨R z,by simpa only [Index.join] using! d⟩
  · rintro ⟨j,h⟩
    exact ⟨_,h,left _ _⟩

theorem domCheck (p : P a) (q : P r) : Testable (fun x => dom (points (a x)) (r x)) :=
  verified (nonemptyP p q) (fun _ => nonempty_iff _ _)

theorem nearCheck (p : P m) (u : P a) (v : P l) :
    Testable (fun x => Near (m x) (points (a x)) (points (l x))) := by
  have cell : Testable (fun x => ∀ i, i < m x → ∀ j, j < m x →
      (pair i j ∈ a x ↔ pair i j ∈ l x)) := by
    apply allBelow (q := fun x i => ∀ j, j < m x → (pair i j ∈ a x ↔ pair i j ∈ l x)) p
    apply allBelow (q := fun (z : α × Nat) j =>
      (pair z.2 j ∈ a z.1 ↔ pair z.2 j ∈ l z.1)) (p.comp P.self.fst)
    exact (memCheck (P.self.fst.snd.pairing P.self.snd) (u.comp P.self.fst.fst)).iff
      (memCheck (P.self.fst.snd.pairing P.self.snd) (v.comp P.self.fst.fst))
  have rows := allBelow (q := fun x i => dom (points (a x)) i ↔ dom (points (l x)) i) p
    ((domCheck (u.comp P.self.fst) P.self.snd).iff (domCheck (v.comp P.self.fst) P.self.snd))
  obtain ⟨_,k,h⟩ := cell.and rows
  exact verified k fun x => (h x).trans ⟨fun ⟨e,f⟩ => ⟨e,f⟩,fun y => ⟨y.bit,y.has⟩⟩

theorem offCheck (z : P r) (p : P c) (q : P d) :
    Testable (fun x => Off (r x) (c x) (d x)) := by
  have y := nearCheck p.fst (setRowP p.snd z (P.const [])) (setRowP q.snd z (P.const []))
  simp only [points_setRow,points_nil] at y
  exact (leCheck p.fst q.fst).and y

theorem gainCheck (p : P l) (a : P n) : Testable (fun x => Gain (l x) (n x)) :=
  (ltCheck a.leftN (lengthP p)).and (verified ((lookupP p a.leftN).test (P.const 0)) (by simp))

end TLCA18.Witness
