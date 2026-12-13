import TaggedStable

/-! A positive certificate for an observation at a particular group.
Inside the marker the body is only required to be connected by a path.
The marker and every subsequent argument are outside that path. -/
namespace TLCA18.Tagged
open Interaction T Index Degree

def Shows (s : Store) (i : Nat) (p : T) :=
  ∃ t l, Across s.m (s.body i) t ∧ (∀ a ∈ l, parameter s.m a) ∧
    Red p (markSpine (t ⬝ label i) l)

variable {s : Store} {p q t : T} {i j k : Nat}

theorem ofExposed (h : Exposed s.m i p) : Shows s i p := by
  obtain ⟨_,l,d,a,b⟩ := h
  obtain ⟨_,rfl,x⟩ := shapeOf d
  exact ⟨_,l,(Across.beta x).1,a,b⟩

theorem hasMarker (u : Across s.m (s.body i) t) (l : List T) :
    Marker l.length (markSpine (t ⬝ label i) l) := by
  induction l with
  | nil => exact .tag _ (along u).2.1
  | cons _ _ ih => exact .push ih

namespace Shows

theorem base (a : Across s.m (s.body i) t) : Shows s i (t ⬝ label i) :=
  ⟨_,[],a,by simp,.refl⟩

theorem back (d : Red p q) (h : Shows s i q) : Shows s i p := by
  obtain ⟨_,_,a,b,e⟩ := h
  exact ⟨_,_,a,b,d.trans e⟩

theorem push (h : Shows s i p) (e : Reaches (parameter s.m) q) : Shows s i (p ⬝ q) := by
  obtain ⟨_,l,a,x,r⟩ := h
  obtain ⟨v,d,b⟩ := e
  exact ⟨_,v::l,a,by simpa using And.intro b x,by simpa [markSpine] using r.app d⟩

theorem answer (h : Shows s i p) : AnswerX s.m p ↔ AnswerX s.m (s.body i) := by
  obtain ⟨t,l,u,x,d⟩ := h
  apply (betaX d).trans
  clear d
  induction l with
  | nil => exact (appAnswer (along u).2.1 (labelMem _ _)).trans (along u).2.2.symm
  | cons a l ih =>
    exact (appAnswer (hasMarker u l).noLam (x _ (List.Mem.head _))).trans
      (ih (fun v w => x v (List.mem_cons_of_mem _ w)))

theorem forward (d : Red p q) (h : Shows s i p) : Shows s i q := by
  obtain ⟨t,l,u,x,b⟩ := h
  obtain ⟨r,e,f⟩ := d.join b
  apply back e
  clear e b
  induction l generalizing r with
  | nil =>
    obtain ⟨_,_,rfl,a,g⟩ := f.app_inv (along u).2.1
    rw [(labelNormal _).rigid g]
    exact base (u.trans (Across.beta a).1)
  | cons v l ih =>
    obtain ⟨_,_,rfl,a,g⟩ := f.app_inv (hasMarker u l).noLam
    exact (ih (fun z w => x z (List.mem_cons_of_mem _ w)) _ a).push
      (returnsX _ (x _ (List.Mem.head _)) g)

theorem move (g : R j = R k) (d : Link s.m j k p q) (h : Shows s i p) :
    ∃ n, R n = R i ∧ Shows s n q := by
  obtain ⟨t,l,u,x,b⟩ := h
  obtain ⟨r,e,f⟩ := d.red b
  suffices z : ∃ n, R n = R i ∧ Shows s n r by
    obtain ⟨_,w,a⟩ := z
    exact ⟨_,w,back e a⟩
  clear e b
  induction l generalizing r with
  | nil =>
    change Link _ _ _ (t ⬝ label i) r at f
    cases f with
    | app a c =>
      rw [c.rigid (labelNormal _)]
      exact ⟨_,rfl,base (u.trans (linkRoute g a))⟩
    | mark y z =>
      obtain ⟨_,w,_⟩ := shapeOf y
      have h := congrArg Labels.index (T.app.inj w).2
      simp only [label,Labels.readIndex,Nat.succ.injEq] at h
      exact ⟨k,g.symm.trans h.symm,ofExposed (.base z)⟩
  | cons v l ih =>
    change Link _ _ _ (markSpine (t ⬝ label i) l ⬝ v) r at f
    cases f with
    | mark y _ => exact (noInner y (.push (hasMarker u l))).elim
    | app a c =>
      obtain ⟨_,w,h⟩ := ih (fun z r => x z (List.mem_cons_of_mem _ r)) _ a
      exact ⟨_,w,h.push (passX g c (x _ (List.Mem.head _)))⟩

end Shows

end TLCA18.Tagged
