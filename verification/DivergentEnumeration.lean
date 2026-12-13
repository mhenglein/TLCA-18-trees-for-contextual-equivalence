import DivergentCost

/-! The negative side of a failed probe is enumerable in the first
jump. Equality of two given finite profiles is decidable in the second. -/
namespace TLCA18.Divergent
open Interaction T Index Oracle Ber

variable {α : Type} [Enc α] [Full α] {B : Pred} {X : T → Prop}
  {p q : α → T} {l r : α → List T}

omit [Full α] in
theorem allEntries {g : α → T → Prop} (d : P l)
    (h : Semi B (fun z : α × T => g z.1 z.2)) : Semi B (fun x => ∀ u ∈ l x, g x u) := by
  obtain ⟨f,a,b,c⟩ := h
  refine ⟨fun z => (l z.1).all (fun u => f ((z.1,u),z.2)),?_,?_,?_⟩
  · apply P.all (d.comp P.self.fst)
    exact a.comp ((P.self.fst.fst.mk P.self.snd).mk P.self.fst.snd)
  · intro x s y u k
    exact b (x,u) s (List.all_eq_true.mp y u k)
  · intro x w
    simp only [List.all_eq_true]
    generalize l x = t at w ⊢
    induction t with
    | nil => exact ⟨0,by simp⟩
    | cons u v ih =>
      simp only [List.forall_mem_cons] at w
      obtain ⟨i,a⟩ := c (x,u) w.1
      obtain ⟨j,b⟩ := ih w.2
      refine ⟨max i j,fun s h => ?_⟩
      exact List.forall_mem_cons.mpr ⟨a s (by omega),b s (by omega)⟩

omit [Full α] in
theorem passCost {w : α → List Nat} (d : Enumerable X) (a : P l) (b : P w) :
    Semi zero (fun x => passes X (l x) (subst (w x))) :=
  allEntries (g := fun x u => Reaches X (u.sub (subst (w x)))) a
    (reachCost d (substP.comp ((b.comp P.self.fst).mk P.self.snd)))

theorem sameCost (d : Enumerable X) (a : P l) (b : P r) :
    Semi second (fun x => ∀ s, passes X (l x) s ↔ passes X (r x) s) := by
  have m : Semi first (fun z : α × List Nat =>
      ¬ (passes X (l z.1) (subst z.2) ↔ passes X (r z.1) (subst z.2))) :=
    mismatch (passCost d (a.comp P.self.fst) P.self.snd)
      (passCost d (b.comp P.self.fst) P.self.snd)
  apply (refuse (someCode (r := fun x w =>
    ¬ (passes X (l x) (subst w) ↔ passes X (r x) (subst w))) m)).congr
  intro x
  simp only [not_exists,Classical.not_not]
  refine ⟨fun h s => ?_,fun h w => h (subst w)⟩
  obtain ⟨w,t⟩ := finiteSub s (l x ++ r x)
  have aux (u : List T) (e : ∀ p ∈ u, p ∈ l x ++ r x) :
      passes X u (subst w) ↔ passes X u s :=
    forall_congr' fun p => forall_congr' fun g => by rw [t p (e p g)]
  exact (aux _ (fun _ k => List.mem_append_left _ k)).symm.trans
    ((h w).trans (aux _ (fun _ k => List.mem_append_right _ k)))

omit [Full α] in
theorem activityCost (d : Enumerable X) (a : P p) : Semi second (fun x => SA X (p x)) := by
  apply Semi.congr _ (fun x => (floor_iff (X := X) (t := p x)).symm)
  apply someCode (r := fun x l => Floor (p x) l ∧ ∀ u ∈ l, Reaches X u)
  apply (floorCost (a.comp P.self.fst) P.self.snd).and
  exact liftSemi (liftSemi (allEntries (g := fun _ u => Reaches X u) P.self.snd
    (reachCost d P.self.snd)))

omit [Full α] in
theorem liveCost (d : Enumerable X) (a : P p) : Semi second (fun x => Live X (p x)) := by
  apply (someCode (r := fun x w => SA X ((p x).sub (subst w)))
    (activityCost d (substP.comp (P.self.snd.mk (a.comp P.self.fst))))).congr
  intro x
  refine ⟨fun ⟨w,h⟩ => ⟨_,h⟩,?_⟩
  rintro ⟨s,h⟩
  obtain ⟨w,t⟩ := finiteSub s [p x]
  exact ⟨w,by rwa [t _ (.head _)]⟩

theorem cancelCost (d : Enumerable X) (a : P p) (b : P q) :
    Semi second (fun x => Cancel X (p x) (q x)) := by
  apply someCode (r := fun x l => ∃ r, Floor (p x) l ∧ Floor (q x) r ∧
    ∀ s, passes X l s ↔ passes X r s)
  apply someCode (r := fun z : α × List T => fun r =>
    Floor (p z.1) z.2 ∧ Floor (q z.1) r ∧ ∀ s, passes X z.2 s ↔ passes X r s)
  exact (floorCost (a.comp P.self.fst.fst) P.self.fst.snd).and
    ((floorCost (b.comp P.self.fst.fst) P.self.snd).and (sameCost d P.self.fst.snd P.self.snd))

abbrev Trial := Frames × T × T

def Fails (X : T → Prop) (p q : T) (w : Trial) :=
  Hs ((context w.1).fill p id) (loop ⬝ w.2.1) ∧
  Hs ((context w.1).fill q id) (loop ⬝ w.2.2) ∧ ¬ (Reaches X w.2.1 ↔ Reaches X w.2.2)

theorem failCost (d : Enumerable X) (a : P p) (b : P q) :
    Semi first (fun x => ¬ Probe X (p x) (q x)) := by
  have f : Semi first (fun z : α × Trial => Fails X (p z.1) (q z.1) z.2) :=
    (liftSemi (runCost (fillP.comp (P.self.snd.fst.mk (a.comp P.self.fst)))
      ((P.const loop).app P.self.snd.snd.fst))).and
    ((liftSemi (runCost (fillP.comp (P.self.snd.fst.mk (b.comp P.self.fst)))
      ((P.const loop).app P.self.snd.snd.snd))).and
    (mismatch (reachCost d P.self.snd.snd.fst) (reachCost d P.self.snd.snd.snd)))
  apply (someCode (r := fun x w => Fails X (p x) (q x) w) f).congr
  intro x
  constructor
  · rintro ⟨⟨l,u,v⟩,e,g,n⟩ h
    exact n (h (context l) u v e g)
  · intro h
    apply Classical.byContradiction
    intro m
    apply h
    intro C u v e g
    obtain ⟨l,rfl⟩ := covers C
    exact Classical.byContradiction fun n => m ⟨(l,u,v),e,g,n⟩

theorem enterCost (d : Enumerable X) (a : P p) (b : P q) :
    Semi second (fun x => Enter X (p x) (q x)) :=
  (liftSemi (refuse (weakCost a))).and ((liftSemi (refuse (weakCost b))).and
    ((liftSemi (failCost d a b)).or ((liveCost d a).or (liveCost d b))))

theorem leaveCost (d : Enumerable X) (a : P p) (b : P q) :
    Semi second (fun x => Leave X (p x) (q x)) :=
  ((refuse (failCost d a b)).congr (fun _ => Classical.not_not)).and (cancelCost d a b)

end TLCA18.Divergent
