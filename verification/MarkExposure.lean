import MarkFrame

/-! Semantic exposure for the enlarged parameter.  The only new argument is
    the identity.  The path/frame construction never reaches that argument,
    while a marked payload is tested directly by relative strong activity. -/
namespace TLCA18.Degree
open Interaction T Index Ber

def markSpine (p : T) (l : List T) := l.foldr (fun a r => r ⬝ a) p

def markExposed (m : Bank) (i : Nat) (t : T) :=
  ∃ u l, Red (m.term i) u ∧ (∀ a ∈ l, markSet m a) ∧
    Red t (markSpine u l)

variable {m : Bank} {i j : Nat} {p q r t u v : T}

theorem markInvariant (d : Red p q) : MarkAnswer m p ↔ MarkAnswer m q :=
  Classification.Returns.stable (markSet.returns m) d

theorem markAppAnswer (d : ¬ CanLam p) (x : markSet m q) :
    MarkAnswer m (p ⬝ q) ↔ MarkAnswer m p := by
  constructor
  · rintro ⟨_,r,h⟩
    obtain ⟨_,_,rfl,k,_⟩ := r.app_inv d
    cases h with
    | root z =>
        exact (root_iff.mp ((root_red r).mpr z) ⟨_,.refl,d⟩).elim
    | app a _ => exact ⟨_,k,a⟩
  · rintro ⟨_,r,a⟩
    exact ⟨_,r.left _,.app a x⟩

theorem markExposed.base (d : Red (m.term i) p) : markExposed m i p :=
  ⟨_,[],d,by simp,.refl⟩

theorem markExposed.back (d : Red p q) (h : markExposed m i q) :
    markExposed m i p := by
  obtain ⟨_,_,r,a,b⟩ := h
  exact ⟨_,_,r,a,d.trans b⟩

theorem markExposed.push (h : markExposed m i p)
    (a : Reaches (markSet m) q) : markExposed m i (p ⬝ q) := by
  obtain ⟨_,l,d,g,r⟩ := h
  obtain ⟨v,e,x⟩ := a
  exact ⟨_,v::l,d,by simpa using And.intro x g,by
    simpa [markSpine] using r.app e⟩

theorem markExposed.answer (h : markExposed m i p) :
    MarkAnswer m p ↔ MarkAnswer m (m.term i) := by
  obtain ⟨u,l,d,g,r⟩ := h
  have w : ¬ CanLam (markSpine u l) ∧
      (MarkAnswer m (markSpine u l) ↔ MarkAnswer m u) := by
    clear r
    induction l with
    | nil => exact ⟨blind d,Iff.rfl⟩
    | cons a l ih =>
        obtain ⟨k,t⟩ := ih (fun b z => g b (List.mem_cons_of_mem _ z))
        exact ⟨(by simpa [markSpine] using app_not_lam k),
          (markAppAnswer k (g a (List.Mem.head _))).trans t⟩
  exact (markInvariant r).trans (w.2.trans (markInvariant d).symm)

theorem Link.markRootDiff (h : Link m i j p q) (z : Root p)
    (n : ¬ MarkAnswer m q) :
    markExposed m i p ∧ markExposed m j q := by
  have top : Top q := Classical.byContradiction fun k =>
    n ⟨_,.refl,.root (root_iff.mpr k)⟩
  obtain ⟨_,r,t⟩ := top
  obtain ⟨_,s,g⟩ := h.symm.red r
  have bad := root_iff.mp ((root_red s).mp z)
  cases g with
  | var => exact (bad ⟨_,.refl,trivial⟩).elim
  | lam => exact (bad ⟨_,.refl,trivial⟩).elim
  | app f _ => exact (bad ⟨_,.refl,fun k => t (f.symm.can k)⟩).elim
  | mark a b => exact ⟨.back s (.base b),.back r (.base a)⟩

theorem Link.markWitness (h : Link m i j p q)
    (s : Active (markSet m) p) (n : ¬ MarkAnswer m q) :
    markExposed m i p ∧ markExposed m j q := by
  induction s generalizing q with
  | root z => exact h.markRootDiff z n
  | app _ x ih =>
    cases h with
    | mark a b => exact ⟨.base a,.base b⟩
    | @app _ z _ _ f g =>
      have y := g.passMark x
      have no : ¬ MarkAnswer m z := by
        intro a
        obtain ⟨_,r,t⟩ := a
        obtain ⟨_,e,z⟩ := y
        exact n ⟨_,r.app e,.app t z⟩
      obtain ⟨a,b⟩ := ih f no
      exact ⟨a.push ⟨_,.refl,x⟩,b.push y⟩

theorem Link.markChange (h : Link m i j p q)
    (s : MarkAnswer m p) (n : ¬ MarkAnswer m q) :
    markExposed m i p ∧ markExposed m j q := by
  obtain ⟨_,d,a⟩ := s
  obtain ⟨_,e,g⟩ := h.red d
  obtain ⟨x,y⟩ := g.markWitness a (fun u => n ((markInvariant e).mpr u))
  exact ⟨x.back d,y.back e⟩

theorem Link.markDiff (h : Link m i j p q) :
    ¬ (MarkAnswer m p ↔ MarkAnswer m q) ↔
      markExposed m i p ∧ markExposed m j q ∧
        ¬ (MarkAnswer m (m.term i) ↔ MarkAnswer m (m.term j)) := by
  have x (a : markExposed m i p) (b : markExposed m j q) :
      (MarkAnswer m p ↔ MarkAnswer m q) ↔
        (MarkAnswer m (m.term i) ↔ MarkAnswer m (m.term j)) :=
    iff_congr a.answer b.answer
  constructor
  · intro u
    have w : markExposed m i p ∧ markExposed m j q := by
      by_cases s : MarkAnswer m p
      · exact h.markChange s (fun d => u ⟨fun _ => d,fun _ => s⟩)
      · exact (h.symm.markChange (Classical.byContradiction (fun d =>
          u ⟨fun a => (s a).elim,fun b => (d b).elim⟩)) s).symm
    exact ⟨w.1,w.2,fun e => u ((x w.1 w.2).mpr e)⟩
  · rintro ⟨a,b,d⟩ e
    exact d ((x a b).mp e)

theorem markBankEq (m : Bank) (i j) :
    MarkAgree m (m.term i) (m.term j) ↔
      (MarkAnswer m (m.term i) ↔ MarkAnswer m (m.term j)) := by
  apply (named_equiv (.active (markSet m))).trans
  constructor
  · intro h
    have r := h .hole
    simp only [Context.fill,ren_id] at r
    exact r
  · intro e C
    have l : Link m i j (m.term i) (m.term j) := .mark .refl .refl
    exact Classical.byContradiction fun d => ((l.fill C id).markDiff.mp d).2.2 e

end TLCA18.Degree
