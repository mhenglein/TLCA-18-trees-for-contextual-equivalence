import WitnessEngine

/-! Local rules for an action. A cell below the cutoff can be
introduced only if the acting register had reserved it earlier. -/
namespace TLCA18.Witness
open Index Oracle

def Live (v : Reg) := ph v = 1 ∨ ph v = 2 ∨ ph v = 3

def Future (v : Reg) (i j : Nat) := i = atRow v ∧
  ((ph v = 1 ∧ j ∈ data v) ∨ ((ph v = 1 ∨ ph v = 2) ∧ j ∈ lastSet v))

structure Ready (c : Box) (v : Reg) : Prop where
  inside : Live v → atRow v < c.1
  mid : ph v = 1 → Small c.1 (data v)
  ends : ph v = 1 ∨ ph v = 2 → Small c.1 (lastSet v)
  safe : ph v = 1 → ∀ j ∈ lastSet v, points c.2 (pair (atRow v) j) → j ∈ data v
  positive : ph v = 3 → dom (points c.2) (atRow v)

structure Sound (s : State) : Prop where
  good : Good s.1
  ready : ∀ p, Ready s.1 (slot s p)
  apart : ∀ p q, p < q → Live (slot s p) → Live (slot s q) →
    atRow (slot s p) ≠ atRow (slot s q)

/-- The only permitted exception to ordinary extension is a change to
the active row of the register being advanced. -/
structure Action (c : Box) (v : Reg) (d : Box) (u : Reg) : Prop where
  progress : ph v < ph u
  cap : ph u ≤ 4
  good : Good d
  wide : c.1 ≤ d.1
  ready : Ready d u
  origin : Live u → c.1 ≤ atRow u ∨ Live v ∧ atRow u = atRow v
  frame : ∀ i, i < c.1 → (Live v → i ≠ atRow v) →
    (dom (points c.2) i ↔ dom (points d.2) i) ∧
    ∀ j, j < c.1 → (points c.2 (pair i j) ↔ points d.2 (pair i j))
  reserve : ∀ i, i < c.1 → ∀ j, j < c.1 →
    (points d.2 (pair i j) ∨ Future u i j) →
      (points c.2 (pair i j) ∨ Future v i j) ∧
      (points c.2 (pair i j) → points d.2 (pair i j))

variable {s : State} {v u : Reg} {p q i j r : Nat} {c d : Box} {a : Word}

theorem Future.live (f : Future v i j) : Live v := by
  rcases f.2 with h|h
  · exact .inl h.1
  · exact h.1.imp_right Or.inl

theorem off_bits (h : Off r c d) (b : i < c.1) (f : i ≠ r) :
    (dom (points c.2) i ↔ dom (points d.2) i) ∧
    ∀ j, j < c.1 → (points c.2 (pair i j) ↔ points d.2 (pair i j)) := by
  constructor
  · simpa [f] using Near.has h.2 i b
  · intro j g
    simpa [f] using Near.bit h.2 i b j g

theorem off_edit (h : Off r c d) (a) : Off r c (edit d r a) := by
  refine ⟨h.1,?_⟩
  simpa only [edit,Away,points_setRow,put_twice] using h.2

theorem edit_away (c r a) : Off r c (edit c r a) :=
  off_edit ⟨Nat.le_refl _,Near.refl _ _⟩ _

theorem ext_reserve (c) : Ext c (reserve c) :=
  ⟨Nat.le_succ _,Near.refl _ _⟩

theorem Good.reserveBox (h : Good c) : Good (reserve c) := by
  intro z e
  exact ⟨Nat.lt_succ_of_lt (h _ e).1,Nat.lt_succ_of_lt (h _ e).2⟩

theorem off_ext (h : Off r c d) (b : c.1 ≤ r) : Ext c d := by
  refine ⟨h.1,fun i f => (off_bits h f (by omega)).2,fun i f => (off_bits h f (by omega)).1⟩

theorem ready_done (c) : Ready c done := by
  constructor <;> simp [Live,done,ph]

theorem ready_idle (c) : Ready c idle := by
  constructor <;> simp [Live,idle,ph]

theorem ordinary (a : ph v = 0) (h : Ext c d) (g : Good d)
    (b : Ready d u) (t : 0 < ph u) (w : ph u ≤ 4) (f : Live u → c.1 ≤ atRow u) :
    Action c v d u := by
  refine ⟨by omega,w,g,h.1,b,fun l => .inl (f l),
    fun i x _ => ⟨Near.has h.2 i x,Near.bit h.2 i x⟩,?_⟩
  intro i x j y k
  have eq := Near.bit h.2 i x j y
  refine ⟨?_,eq.mp⟩
  rcases k with e|e
  · exact .inl (eq.mpr e)
  · exact (Nat.not_le_of_lt x (e.1.symm ▸ f e.live)).elim

theorem at_start {e : Ticket} (a : ph v = 0) {b : StartData}
    (h : initial e c.1 (reserve c) b) :
    Action c v (edit b.1 c.1 [0]) (grow c.1 b.2) := by
  have ext := (ext_reserve c).off c.1 |>.trans h.2.1
  have g : c.1 < b.1.1 := h.2.1.1
  apply ordinary a (off_ext (off_edit ext _) (Nat.le_refl _))
    (h.1.edit g (by simp [Small]; omega)) _ (by simp [ph,grow]) (by simp [ph,grow])
    (fun _ => Nat.le_refl _)
  constructor
  · exact fun _ => g
  · simp [ph,grow]
  · simp [ph,grow]
  · simp [ph,grow]
  · exact fun _ => ⟨0,by simp only [edit,grow,atRow,points_setRow,put_here]; simp [points]⟩

theorem at_cycle {e : Ticket} (a : ph v = 0) {b : StartData} {l : CycleData}
    (h : initial e c.1 (reserve c) b) (k : cycle e c.1 b.1 l) :
    Action c v (edit l.1 c.1 l.2.1) (waiting c.1 l) := by
  obtain ⟨good,off,sm,sy,st,mid,_⟩ := k
  have ext := (((ext_reserve c).off c.1).trans h.2.1).trans off
  have lt : c.1 < l.1.1 := Nat.lt_of_lt_of_le h.2.1.1 off.1
  apply ordinary a (off_ext (off_edit ext _) (Nat.le_refl _))
    (good.edit lt sm) _ (by simp [ph,waiting]) (by simp [ph,waiting]) (fun _ => Nat.le_refl _)
  constructor
  · exact fun _ => lt
  · exact fun _ => sy
  · exact fun _ => st
  · intro _ j u t
    apply mid j _ u
    simpa only [edit,points_setRow,atRow,waiting,put_here] using! t
  · simp [ph,waiting]

theorem change_one (kv : Live v)
    (f : ph v < ph u) (b : ph u ≤ 4) (d₀ : Good d) (o : Off (atRow v) c d)
    (r : Ready d u) (t : Live u → atRow u = atRow v)
    (k : ∀ j, j < c.1 → (points d.2 (pair (atRow v) j) ∨ Future u (atRow v) j) →
      (points c.2 (pair (atRow v) j) ∨ Future v (atRow v) j) ∧
      (points c.2 (pair (atRow v) j) → points d.2 (pair (atRow v) j))) :
    Action c v d u := by
  refine ⟨f,b,d₀,o.1,r,fun l => .inr ⟨kv,t l⟩,fun _ n e => off_bits o n (e kv),?_⟩
  intro i x j y w
  by_cases eq : i = atRow v
  · subst i
    exact k j y w
  have a₀ := (off_bits o x eq).2 j y
  exact ⟨.inl (a₀.mpr (w.resolve_right fun a => eq (a.1.trans (t a.live)))),a₀.mp⟩

theorem at_middle (g : Good c) (h : Ready c v) (a : ph v = 1) :
    Action c v (edit c (atRow v) (data v)) (nextWait v) := by
  apply change_one (u := nextWait v) (.inl a) (by rw [a]; simp [nextWait,ph])
    (by simp [nextWait,ph]) (g.edit (h.inside (.inl a)) (h.mid a)) (edit_away _ _ _)
    _ (fun _ => rfl)
  · intro j _ b
    simp only [points_setRow,put_here,Future,nextWait,ph,atRow,data,lastSet] at b ⊢
    simp only [points] at b ⊢
    have s := h.safe a j
    change v.1 = 1 at a
    simp only [data,lastSet,atRow,points] at s
    grind
  · constructor
    · exact fun _ => h.inside (.inl a)
    · simp [nextWait,ph]
    · exact fun _ => h.ends (.inl a)
    · simp [nextWait,ph]
    · simp [nextWait,ph]

theorem at_last (g : Good c) (h : Ready c v) (a : ph v = 2) :
    Action c v (edit c (atRow v) (lastSet v)) done := by
  have y : Live v := .inr (.inl a)
  apply change_one y (by rw [a]; decide) (by decide)
    (g.edit (h.inside y) (h.ends (.inr a))) (edit_away _ _ _)
    (ready_done _) (by simp [Live,ph,done])
  intro j _ b
  have w := b.resolve_right (fun z => by have := z.live; simp [Live,ph,done] at this)
  have z : j ∈ lastSet v := by simpa only [points_setRow,put_here] using! w
  exact ⟨.inr ⟨rfl,.inr ⟨.inr a,z⟩⟩,fun _ => w⟩

theorem at_stop (g : Good c) (h : Ready c v) (a : ph v = 3) :
    Action c v (stop c (atRow v)) done := by
  have y : Live v := .inr (.inr a)
  apply change_one y (by rw [a]; decide) (by decide)
    (g.reserveBox.edit (Nat.lt_succ_of_lt (h.inside y)) (by simp [Small,reserve]))
    (off_edit ((ext_reserve c).off _) _) (ready_done _) (by simp [Live,ph,done])
  intro j b z
  have w := z.resolve_right (fun z => by have := z.live; simp [Live,ph,done] at this)
  simp only [points_setRow,put_here] at w
  simp [points,show j ≠ c.1 by omega] at w

theorem at_add {e : Ticket} {b : TestData}
    (i : ph v = 0) (g : Good c) (h : Ready c u) (q : ph u = 3)
    (k : trial e (atRow u) a c b) : Action c v (add c (atRow u) b) done := by
  obtain ⟨good,off,sm,fr,_⟩ := k
  have t := h.inside (.inr (.inr q))
  have lt := Nat.lt_of_lt_of_le t off.1
  apply ordinary i _ (good.edit lt ?_) (ready_done _) (by decide) (by decide)
    (by simp [Live,ph,done])
  · have o : Off (atRow u) c (add c (atRow u) b) := off_edit off _
    refine ⟨o.1,?_,?_⟩
    · intro r x j y
      by_cases e : r = atRow u
      · subst r
        have miss : j ∉ b.2.1 := fun n => Nat.not_le_of_lt y (fr _ n)
        simp only [points_setRow,put_here]
        simp [points,mem_cols,miss]
      · exact (off_bits o x e).2 j y
    · intro r x
      by_cases e : r = atRow u
      · subst r
        have pos := h.positive q
        obtain ⟨j,p⟩ := pos
        exact iff_of_true (h.positive q) ⟨j,by
          simp only [points_setRow,put_here]
          exact List.mem_append.mpr (.inl (mem_cols.mpr p))⟩
      · exact (off_bits o x e).1
  · intro j w
    exact (List.mem_append.mp w).elim ((g.small _).lift off.1 j) (sm j)

end TLCA18.Witness
