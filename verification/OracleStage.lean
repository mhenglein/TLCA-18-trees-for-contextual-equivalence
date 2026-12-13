import OraclePrefix

/-! Uniform stage approximations. A finite oracle prefix bounds only
the current test. It does not bound the use on a given input. -/
namespace TLCA18.Oracle
open Index

variable {α β : Type} [Enc α] [Enc β] {A B : Pred} {Q U : α → Prop}

abbrev Test (α : Type) := α × List Nat → Bool

def Semi (B : Pred) (Q : α → Prop) :=
  ∃ f : Test α, P f ∧
    (∀ x s, f (x,prefixOf B s) = true → Q x) ∧
    ∀ x, Q x → ∃ k, ∀ s, k ≤ s → f (x,prefixOf B s) = true

/-- Finite maxima taken after fixing the input. -/
theorem uniform {q : Nat → Nat → Prop} (n : Nat)
    (h : ∀ i, i < n → ∃ k, ∀ s, k ≤ s → q i s) :
    ∃ k, ∀ s, k ≤ s → ∀ i, i < n → q i s := by
  induction n with
  | zero => exact ⟨0,fun _ _ i b => (Nat.not_lt_zero i b).elim⟩
  | succ n ih =>
    obtain ⟨a,u⟩ := ih (fun i r => h i (by omega))
    obtain ⟨b,v⟩ := h n (by omega)
    refine ⟨max a b,fun s d i r => ?_⟩
    by_cases e : i = n
    · subst i; exact v s (by omega)
    · exact u s (by omega) i (by omega)

def search (f : α × List Nat × Nat → Bool) (x : α) (l : List Nat) :=
  (List.range (l.length+1)).any fun k =>
    (List.range (l.length+1)).any fun t => f (x,cut l k,t)

theorem searchP {f : α × List Nat × Nat → Bool} (h : P f) :
    P (fun z : α × List Nat => search f z.1 z.2) := by
  unfold search
  apply P.any
  · numeric [lengthP]
  apply P.any
  · numeric [lengthP]
  apply h.comp
  numeric [cutP]

theorem certificate {f : α × List Nat × Nat → Bool} (h : P f)
    (r : ∀ x, Q x ↔ ∃ k t, f (x,prefixOf B k,t) = true) : Semi B Q := by
  refine ⟨_,searchP h,?_,?_⟩
  · intro x s w
    simp only [search,length_prefix,List.any_eq_true,List.mem_range,Nat.lt_succ_iff] at w
    obtain ⟨k,d,t,_,b⟩ := w
    exact (r x).mpr ⟨k,t,by rwa [cut_prefix d] at b⟩
  · intro x w
    obtain ⟨k,t,c⟩ := (r x).mp w
    refine ⟨max k t,fun s u => ?_⟩
    simp only [search,length_prefix,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]
    exact ⟨k,by omega,t,by omega,by rwa [cut_prefix (show k ≤ s by omega)]⟩

theorem finiteTest {f : α × List Nat → Bool} (h : P f)
    (r : ∀ x, Q x ↔ ∃ k, f (x,prefixOf B k) = true) : Semi B Q := by
  apply certificate (f := fun p => f (p.1,p.2.1)) (h.comp (P.self.fst.mk P.self.snd.fst))
  simpa using r

theorem ce_iff : CE B A ↔ Semi B A := by
  constructor
  · rintro ⟨_,h,r⟩; exact certificate h r
  · rintro ⟨f,h,v,r⟩
    refine ⟨_,h.comp (P.self.fst.mk P.self.snd.fst),fun x => ⟨fun y => ?_,?_⟩⟩
    · obtain ⟨k,a⟩ := r x y
      exact ⟨k,0,a k (Nat.le_refl _)⟩
    · rintro ⟨k,_,c⟩; exact v x k c

theorem Semi.congr (h : Semi B Q) (e : ∀ x, Q x ↔ U x) : Semi B U :=
  (show Q = U from funext fun x => propext (e x)) ▸ h

theorem Semi.comp {g : β → α} (h : Semi B Q) (k : P g) :
    Semi B (fun x => Q (g x)) := by
  obtain ⟨_,a,b,c⟩ := h
  exact ⟨_,a.comp ((k.comp P.self.fst).mk P.self.snd),fun x => b (g x),fun x => c (g x)⟩

theorem basic {f : α → Bool} (h : P f) : Semi B (fun x => f x = true) :=
  ⟨_,h.comp P.self.fst,fun _ _ v => v,fun _ v => ⟨0,fun _ _ => v⟩⟩

theorem Semi.and (h : Semi B Q) (k : Semi B U) : Semi B (fun x => Q x ∧ U x) := by
  obtain ⟨_,a,b,c⟩ := h
  obtain ⟨_,d,e,f⟩ := k
  refine ⟨_,a.conj d,fun x s v => ?_,fun x v => ?_⟩
  · obtain ⟨r,t⟩ := Bool.and_eq_true_iff.mp v
    exact ⟨b x s r,e x s t⟩
  · obtain ⟨i,r⟩ := c x v.1
    obtain ⟨j,t⟩ := f x v.2
    exact ⟨max i j,fun s l => Bool.and_eq_true_iff.mpr ⟨r s (by omega),t s (by omega)⟩⟩

theorem Semi.or (h : Semi B Q) (k : Semi B U) : Semi B (fun x => Q x ∨ U x) := by
  obtain ⟨_,a,b,c⟩ := h
  obtain ⟨_,d,e,f⟩ := k
  refine ⟨_,a.disj d,fun x s v => (Bool.or_eq_true_iff.mp v).imp (b x s) (e x s),?_⟩
  rintro x (v|v)
  · obtain ⟨i,r⟩ := c x v
    exact ⟨i,fun s l => Bool.or_eq_true_iff.mpr (.inl (r s l))⟩
  · obtain ⟨i,r⟩ := f x v
    exact ⟨i,fun s l => Bool.or_eq_true_iff.mpr (.inr (r s l))⟩

theorem project {q : α → Nat → Prop} (h : Semi B (fun p : α × Nat => q p.1 p.2)) :
    Semi B (fun x => ∃ i, q x i) := by
  obtain ⟨f,a,b,c⟩ := h
  apply certificate (f := fun p => f ((p.1,p.2.2),p.2.1))
    (a.comp ((P.self.fst.mk P.self.snd.snd).mk P.self.snd.fst))
  intro x
  constructor
  · rintro ⟨i,d⟩
    obtain ⟨s,t⟩ := c (x,i) d
    exact ⟨s,i,t s (Nat.le_refl _)⟩
  · rintro ⟨s,i,g⟩; exact ⟨i,b (x,i) s g⟩

theorem bounded {q : α → Nat → Prop} {n : α → Nat} (d : P n)
    (h : Semi B (fun p : α × Nat => q p.1 p.2)) :
    Semi B (fun x => ∀ i, i < n x → q x i) := by
  obtain ⟨f,a,b,c⟩ := h
  refine ⟨fun p => (List.range (n p.1)).all fun i => f ((p.1,i),p.2),?_,?_,?_⟩
  · apply P.all (d.comp P.self.fst).range
    exact a.comp ((P.self.fst.fst.mk P.self.snd).mk P.self.fst.snd)
  · intro x s v i r
    exact b (x,i) s (List.all_eq_true.mp v i (List.mem_range.mpr r))
  · intro x v
    simp only [List.all_eq_true,List.mem_range]
    exact uniform _ fun i r => c (x,i) (v i r)

end TLCA18.Oracle
