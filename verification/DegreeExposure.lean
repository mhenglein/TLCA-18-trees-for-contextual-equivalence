import DegreeFrame

/-! An edge can change the observation only by exposing its two
origins. Accidental matches are safe because each is independently
sufficient to compute the answer at its endpoint. -/
namespace TLCA18.Degree
open Interaction T Index

def spine (p : T) (l : List T) := l.foldr (fun a r => r ⬝ a) p
def Exposed (m : Bank) (i : Nat) (t : T) :=
  ∃ u l, Red (m.term i) u ∧ (∀ a ∈ l, target m a) ∧ Red t (spine u l)

variable {m : Bank} {i j : Nat} {p q r t u v : T}

theorem Exposed.base (d : Red (m.term i) p) : Exposed m i p :=
  ⟨_,[],d,by simp,.refl⟩

theorem Exposed.back (d : Red p q) (h : Exposed m i q) : Exposed m i p := by
  obtain ⟨_,_,r,a,b⟩ := h
  exact ⟨_,_,r,a,d.trans b⟩

theorem Exposed.push (h : Exposed m i p) (a : Reaches (target m) q) :
    Exposed m i (p ⬝ q) := by
  obtain ⟨_,l,d,g,r⟩ := h
  obtain ⟨v,e,x⟩ := a
  exact ⟨_,v::l,d,by simpa using And.intro x g,r.app e⟩

theorem appAnswer (d : ¬ CanLam p) (x : target m q) :
    Answer m (p ⬝ q) ↔ Answer m p := by
  constructor
  · rintro ⟨_,r,h⟩
    obtain ⟨_,_,rfl,k,_⟩ := r.app_inv d
    cases h with
    | root z => exact (root_iff.mp ((root_red r).mpr z) ⟨_,.refl,d⟩).elim
    | app a _ => exact ⟨_,k,a⟩
  · rintro ⟨_,r,a⟩
    exact ⟨_,r.left _,.app a x⟩

theorem Exposed.answer (h : Exposed m i p) : Answer m p ↔ Root (m.term i) := by
  obtain ⟨u,l,d,g,r⟩ := h
  have w : ¬ CanLam (spine u l) ∧ (Answer m (spine u l) ↔ Answer m u) := by
    clear r
    induction l with
    | nil => exact ⟨blind d,Iff.rfl⟩
    | cons a l ih =>
      obtain ⟨k,t⟩ := ih (fun b z => g b (List.mem_cons_of_mem _ z))
      exact ⟨app_not_lam k,(appAnswer k (g a (List.Mem.head _))).trans t⟩
  exact (invariant r).trans (w.2.trans ((invariant d).symm.trans (closedAnswer (m.closed i))))

theorem Link.rootDiff (h : Link m i j p q) (z : Root p) (n : ¬ Answer m q) :
    Exposed m i p ∧ Exposed m j q := by
  have top : Top q := Classical.byContradiction fun k => n ⟨_,.refl,.root (root_iff.mpr k)⟩
  obtain ⟨_,r,t⟩ := top
  obtain ⟨_,s,g⟩ := h.symm.red r
  have bad := root_iff.mp ((root_red s).mp z)
  cases g with
  | var => exact (bad ⟨_,.refl,trivial⟩).elim
  | lam => exact (bad ⟨_,.refl,trivial⟩).elim
  | app f _ => exact (bad ⟨_,.refl,fun k => t (f.symm.can k)⟩).elim
  | mark a b => exact ⟨.back s (.base b),.back r (.base a)⟩

theorem Link.witness (h : Link m i j p q) (s : Active (target m) p) (n : ¬ Answer m q) :
    Exposed m i p ∧ Exposed m j q := by
  induction s generalizing q with
  | root z => exact h.rootDiff z n
  | app _ x ih =>
    cases h with
    | mark a b => exact ⟨.base a,.base b⟩
    | @app _ z _ _ f g =>
      have y := g.pass x
      have no : ¬ Answer m z := by
        intro a
        obtain ⟨_,r,t⟩ := a
        obtain ⟨_,e,z⟩ := y
        exact n ⟨_,r.app e,.app t z⟩
      obtain ⟨a,b⟩ := ih f no
      exact ⟨a.push ⟨_,.refl,x⟩,b.push y⟩

theorem Link.change (h : Link m i j p q) (s : Answer m p) (n : ¬ Answer m q) :
    Exposed m i p ∧ Exposed m j q := by
  obtain ⟨_,d,a⟩ := s
  obtain ⟨_,e,g⟩ := h.red d
  obtain ⟨x,y⟩ := g.witness a (fun u => n ((invariant e).mpr u))
  exact ⟨x.back d,y.back e⟩

theorem Link.diff (h : Link m i j p q) :
    ¬ (Answer m p ↔ Answer m q) ↔
    Exposed m i p ∧ Exposed m j q ∧ ¬ (Root (m.term i) ↔ Root (m.term j)) := by
  have x (a : Exposed m i p) (b : Exposed m j q) :
      (Answer m p ↔ Answer m q) ↔ (Root (m.term i) ↔ Root (m.term j)) :=
    iff_congr a.answer b.answer
  constructor
  · intro u
    have w : Exposed m i p ∧ Exposed m j q := by
      by_cases s : Answer m p
      · exact h.change s (fun d => u ⟨fun _ => d,fun _ => s⟩)
      · exact (h.symm.change (Classical.byContradiction (fun d =>
          u ⟨fun a => (s a).elim,fun b => (d b).elim⟩)) s).symm
    exact ⟨w.1,w.2,fun e => u ((x w.1 w.2).mpr e)⟩
  · rintro ⟨a,b,d⟩ e
    exact d ((x a b).mp e)

theorem bankEq (m : Bank) (i j) :
    Agree m (m.term i) (m.term j) ↔ (Root (m.term i) ↔ Root (m.term j)) := by
  apply (named_equiv (.active (target m))).trans
  constructor
  · intro h
    have r := h .hole
    simp only [Context.fill,ren_id] at r
    exact (closedAnswer (m := m) (m.closed i)).symm.trans
      (r.trans (closedAnswer (m.closed j)))
  · intro e C
    have l : Link m i j (m.term i) (m.term j) := .mark .refl .refl
    exact Classical.byContradiction fun d => ((l.fill C id).diff.mp d).2.2 e

end TLCA18.Degree
