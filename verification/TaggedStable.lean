import TaggedExposure

/-! The numerical tag can always be read at a fixed position after a
cell is exposed. A path between clean operators cannot change their
observation, even when replacements act inside them. -/
namespace TLCA18.Tagged
open Interaction T Index Ber Degree

def label (i : Nat) := Labels.numeral (R i+1)
theorem labelNormal (i) : Normal (label i) := Labels.numeralNormal _
theorem labelMem (m i) : parameter m (label i) := number m _
theorem labelP : P label := (P.self.rightN.plus (P.const 1)).numeral

structure Store where
  m : Bank
  body : Nat → T
  eff : P body
  clean : ∀ i, Clean (body i)
  dark : ∀ i, ¬ CanLam (body i)
  eqn : ∀ i, m.term i = body i ⬝ label i

variable {s : Store} {p q u t : T} {i j k : Nat}

theorem shapeOf (h : Red (s.m.term i) p) :
    ∃ t, p = t ⬝ label i ∧ Red (s.body i) t := by
  rw [s.eqn] at h
  obtain ⟨_,_,rfl,f,g⟩ := h.app_inv (s.dark i)
  rw [(labelNormal _).rigid g]
  exact ⟨_,rfl,f⟩

theorem zeroMark (h : Red (s.m.term i) p) : Marker 0 p := by
  obtain ⟨_,rfl,e⟩ := shapeOf h
  exact .tag _ fun a => s.dark _ (CanLam.back e a)

theorem noInner (h : Red (s.m.term i) p) (a : Marker (k+1) p) : False := by
  obtain ⟨_,rfl,e⟩ := shapeOf h
  cases a with
  | push x => exact s.clean _ e x

theorem moveMark (h : Link s.m i j p q) (a : Marker k p) : ∃ n, Marker n q := by
  induction a generalizing q with
  | tag n d =>
    cases h with
    | mark _ e => exact ⟨_,zeroMark e⟩
    | app x y =>
      rw [y.rigid (Labels.numeralNormal _)]
      exact ⟨_,.tag n (fun w => d (x.symm.can w))⟩
  | push v ih =>
    cases h with
    | mark _ e => exact ⟨_,zeroMark e⟩
    | app x _ =>
      obtain ⟨_,y⟩ := ih x
      exact ⟨_,.push y⟩

theorem moveClean (h : Link s.m i j p q) (a : Clean p) : Clean q := by
  intro k u r d
  obtain ⟨_,e,f⟩ := h.symm.red r
  obtain ⟨_,z⟩ := moveMark f d
  exact a e z

theorem markSpine_has {l : List T} (d : Red (s.m.term i) u) :
    Marker l.length (markSpine u l) := by
  induction l with
  | nil => exact zeroMark d
  | cons _ _ ih => exact .push ih

theorem cleanAnswer (g : R i = R j) (h : Link s.m i j p q) (d : Clean p) :
    AnswerX s.m p ↔ AnswerX s.m q := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,_,r,_,e⟩ := ((difference g h).mp bad).1
  exact d e (markSpine_has r)

def SafeBody (s : Store) (i : Nat) (p : T) :=
  Clean p ∧ ¬ CanLam p ∧ (AnswerX s.m (s.body i) ↔ AnswerX s.m p)

theorem along (z : Across s.m (s.body i) p) : SafeBody s i p := by
  have go {p q} (h : Across s.m p q) : SafeBody s i q → SafeBody s i p := by
    refine Across.fold (r := fun u v => SafeBody s i v → SafeBody s i u)
      (fun _ a => a) ?_ h
    intro e a g t f b
    obtain ⟨c,d,o⟩ := f b
    rcases readEdge a with ⟨x,y⟩|r|r
    · have v : Link s.m (Degree.b e) (Degree.a e) (dst e) (src e) := by
        rw [x,y]
        exact (Link.mark .refl .refl).wrap _
      exact ⟨moveClean v c,fun u => d (v.symm.can u),o.trans (cleanAnswer g.symm v c)⟩
    · exact ⟨.back r c,fun u => d (CanLam.forward r u),o.trans (betaX r).symm⟩
    · exact ⟨c.next r,fun u => d (CanLam.back r u),o.trans (betaX r)⟩
  exact go z.symm ⟨s.clean i,s.dark i,Iff.rfl⟩

end TLCA18.Tagged
