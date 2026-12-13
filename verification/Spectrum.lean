import BerHard

/-! At level n collapse Ω Nᵢ with Ω I if i = 0 or the (i-1)-th
computation has passed the first n tests. Use only finite syntax. -/
namespace TLCA18.Spectrum
open Interaction T Index Labels Levels Complexity

abbrev Grid := Nat → Matrix

def eligible (f : Grid) (n i : Nat) :=
  i = 0 ∨ ∀ j, j < n → ∃ k, f (i-1) j k = true

def payload (f : Grid) (n : Nat) (t : T) :=
  ∃ i, t = numeral i ∧ eligible f n i

abbrev Linked (f : Grid) (n : Nat) :=
  Simulation.Link True True (payload f n) (payload f n)

def Rel (f : Grid) (n : Nat) (p q : T) :=
  ∃ u v, Red p u ∧ Red q v ∧ Linked f n u v

def Limit (f : Grid) (p q : T) := ∀ n, Rel f n p q

variable {f : Grid} {n m i j k : Nat} {p q r t u v : T}

theorem safe (f n) : Simulation.Safe True (payload f n) := by
  constructor
  · rintro _ _ ⟨i,rfl,_⟩; exact numeralClosed i
  · rintro _ _ ⟨i,rfl,a⟩ b
    exact ⟨i,(numeralNormal i).rigid b.red,a⟩

theorem rigid (l : Linked f n p q) (h : Normal p) : q = p := by
  induction l with
  | var => rfl
  | lam _ ih => cases h with | lam v => rw [ih v]
  | app _ _ a b => cases h with | app _ x y => rw [a x,b y]
  | mark => exact ((loop_stack [_]).noWeak ⟨_,.refl,h.weak⟩).elim

theorem loopStable (l : Linked f n loop q) : q = loop := by
  have a : Normal loopBody := .lam (.app (.var _) (.var _) (.var _))
  change Linked _ _ (loopBody ⬝ loopBody) q at l
  cases l with
  | app x y => rw [rigid x a,rigid y a]; rfl

theorem token (x : payload f n u) (h : Linked f n (loop ⬝ u) t) :
    ∃ v, t = loop ⬝ v ∧ payload f n v := by
  cases h with
  | mark _ _ _ y => exact ⟨_,rfl,y⟩
  | app a b =>
    obtain ⟨i,rfl,k⟩ := x
    rw [loopStable a,rigid b (numeralNormal i)]
    exact ⟨_,rfl,i,rfl,k⟩

theorem chain (a : Linked f n p q) (b : Linked f n q t) : Linked f n p t := by
  induction a generalizing t with
  | var => exact b
  | lam _ ih => cases b with | lam y => exact .lam (ih y)
  | app x y l r =>
    cases b with
    | app j k => exact .app (l j) (r k)
    | mark _ _ u v =>
      obtain ⟨i,rfl,d⟩ := u
      rw [loopStable x.symm,rigid y.symm (numeralNormal i)]
      exact .mark trivial trivial ⟨i,rfl,d⟩ v
  | mark _ _ u v =>
    obtain ⟨_,rfl,w⟩ := token v b
    exact .mark trivial trivial u w

theorem restrict (b : m ≤ n) (h : Linked f n p q) : Linked f m p q := by
  have small {u} : payload f n u → payload f m u := by
    rintro ⟨i,rfl,a⟩
    exact ⟨i,rfl,a.imp_right (fun v j l => v j (Nat.lt_of_lt_of_le l b))⟩
  induction h with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | app _ _ x y => exact .app x y
  | mark _ _ x y => exact .mark trivial trivial (small x) (small y)

theorem Rel.beta (d : Red p q) : Rel f n p q := ⟨_,_,d,.refl,.refl _⟩
theorem Rel.refl (p : T) : Rel f n p p := .beta .refl
theorem Rel.link (d : Linked f n p q) : Rel f n p q := ⟨_,_,.refl,.refl,d⟩

theorem Rel.symm (h : Rel f n p q) : Rel f n q p := by
  obtain ⟨_,_,x,y,z⟩ := h
  exact ⟨_,_,y,x,z.symm⟩

theorem Rel.trans (h : Rel f n p q) (g : Rel f n q r) : Rel f n p r := by
  obtain ⟨_,_,x,y,z⟩ := h
  obtain ⟨_,_,a,b,c⟩ := g
  obtain ⟨_,w,d⟩ := y.join a
  obtain ⟨_,e,l⟩ := z.symm.red (safe _ _) (safe _ _) w
  obtain ⟨_,j,k⟩ := c.red (safe _ _) (safe _ _) d
  exact ⟨_,_,x.trans e,b.trans j,chain l.symm k⟩

theorem Rel.context (h : Rel f n p q) (C : Context) : Rel f n (C.fill p id) (C.fill q id) := by
  obtain ⟨_,_,x,y,z⟩ := h
  exact ⟨_,_,C.red id x,C.red id y,z.fill (safe _ _) (safe _ _) C id⟩

def key (i : Nat) := loop ⬝ numeral i

theorem keyFixed (h : Red (key i) t) : t = key i := by
  obtain ⟨_,rfl,d⟩ := Simulation.unguard h
  rw [(numeralNormal i).rigid d]; rfl

theorem keyLevel : Rel f n (key 0) (key i) ↔ eligible f n i := by
  constructor
  · rintro ⟨_,_,a,b,h⟩
    rw [keyFixed a,keyFixed b] at h
    obtain ⟨_,eq,j,rfl,d⟩ := token ⟨0,rfl,.inl rfl⟩ h
    have u := congrArg Labels.index (T.app.inj eq).2
    rw [readIndex,readIndex] at u
    exact u.symm ▸ d
  · exact fun h => Rel.link (.mark trivial trivial ⟨0,rfl,.inl rfl⟩ ⟨i,rfl,h⟩)

theorem restriction (f : Grid) (e) : Limit f (key 0) (key (e+1)) ↔ Total (f e) := by
  simp only [Limit,keyLevel,eligible,Nat.succ_ne_zero,false_or,Nat.add_sub_cancel]
  exact ⟨fun h j => h (j+1) j (Nat.lt_succ_self _),fun h _ j _ => h j⟩

end TLCA18.Spectrum
