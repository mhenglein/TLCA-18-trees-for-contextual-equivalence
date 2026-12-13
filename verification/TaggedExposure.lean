import TaggedFrame

/-! A cell step changes the answer exactly when both residuals
are exposed and the cell bits differ. This argument needs passX,
since the framed tests allow only exchanges in a single group. -/
namespace TLCA18.Tagged
open Interaction T Index Degree

def Exposed (w : Bank) (i : Nat) (t : T) :=
  ∃ u l, Red (w.term i) u ∧ (∀ a ∈ l, parameter w a) ∧
    Red t (markSpine u l)

variable {w : Bank} {i j : Nat} {p q r t u v : T}

theorem appAnswer (d : ¬ CanLam p) (x : parameter w q) :
    AnswerX w (p ⬝ q) ↔ AnswerX w p := by
  constructor
  · rintro ⟨_,r,h⟩
    obtain ⟨_,_,rfl,k,_⟩ := r.app_inv d
    cases h with
    | root z =>
        exact (root_iff.mp ((root_red r).mpr z) ⟨_,.refl,d⟩).elim
    | app a _ => exact ⟨_,k,a⟩
  · rintro ⟨_,r,a⟩
    exact ⟨_,r.left _,.app a x⟩

theorem Exposed.base (d : Red (w.term i) p) : Exposed w i p :=
  ⟨_,[],d,by simp,.refl⟩

theorem Exposed.back (d : Red p q) (h : Exposed w i q) :
    Exposed w i p := by
  obtain ⟨_,_,r,a,b⟩ := h
  exact ⟨_,_,r,a,d.trans b⟩

theorem Exposed.push (h : Exposed w i p)
    (a : Reaches (parameter w) q) : Exposed w i (p ⬝ q) := by
  obtain ⟨_,l,d,g,r⟩ := h
  obtain ⟨v,e,x⟩ := a
  exact ⟨_,v::l,d,by simpa using And.intro x g,by
    simpa [markSpine] using r.app e⟩

theorem Exposed.answer (h : Exposed w i p) :
    AnswerX w p ↔ AnswerX w (w.term i) := by
  obtain ⟨u,l,d,g,r⟩ := h
  have spine : ¬ CanLam (markSpine u l) ∧
      (AnswerX w (markSpine u l) ↔ AnswerX w u) := by
    clear r
    induction l with
    | nil => exact ⟨blind d,Iff.rfl⟩
    | cons a l ih =>
        obtain ⟨k,t⟩ := ih (fun b z => g b (List.mem_cons_of_mem _ z))
        exact ⟨(by simpa [markSpine] using app_not_lam k),
          (appAnswer k (g a (List.Mem.head _))).trans t⟩
  exact (betaX r).trans (spine.2.trans (betaX d).symm)

theorem rootDiff (h : Link w i j p q) (z : Root p)
    (n : ¬ AnswerX w q) :
    Exposed w i p ∧ Exposed w j q := by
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

theorem giveWitness (g₀ : R i = R j) (h : Link w i j p q)
    (s : Active (parameter w) p) (n : ¬ AnswerX w q) :
    Exposed w i p ∧ Exposed w j q := by
  induction s generalizing q with
  | root z => exact rootDiff h z n
  | app _ x ih =>
    cases h with
    | mark a b => exact ⟨.base a,.base b⟩
    | @app _ z _ _ f g =>
      have y := passX g₀ g x
      have no : ¬ AnswerX w z := by
        intro a
        obtain ⟨_,r,t⟩ := a
        obtain ⟨_,e,z⟩ := y
        exact n ⟨_,r.app e,.app t z⟩
      obtain ⟨a,b⟩ := ih f no
      exact ⟨a.push ⟨_,.refl,x⟩,b.push y⟩

theorem changeObs (g₀ : R i = R j) (h : Link w i j p q)
    (s : AnswerX w p) (n : ¬ AnswerX w q) :
    Exposed w i p ∧ Exposed w j q := by
  obtain ⟨_,d,a⟩ := s
  obtain ⟨_,e,g⟩ := h.red d
  obtain ⟨x,y⟩ := giveWitness g₀ g a (fun u => n ((betaX e).mpr u))
  exact ⟨x.back d,y.back e⟩

theorem difference (g₀ : R i = R j) (h : Link w i j p q) :
    ¬ (AnswerX w p ↔ AnswerX w q) ↔
      Exposed w i p ∧ Exposed w j q ∧
        ¬ (AnswerX w (w.term i) ↔ AnswerX w (w.term j)) := by
  have x (a : Exposed w i p) (b : Exposed w j q) :
      (AnswerX w p ↔ AnswerX w q) ↔
        (AnswerX w (w.term i) ↔ AnswerX w (w.term j)) :=
    iff_congr a.answer b.answer
  constructor
  · intro u
    have both : Exposed w i p ∧ Exposed w j q := by
      by_cases s : AnswerX w p
      · exact changeObs g₀ h s (fun d => u ⟨fun _ => d,fun _ => s⟩)
      · exact (changeObs g₀.symm h.symm (Classical.byContradiction (fun d =>
          u ⟨fun a => (s a).elim,fun b => (d b).elim⟩)) s).symm
    exact ⟨both.1,both.2,fun e => u ((x both.1 both.2).mpr e)⟩
  · rintro ⟨a,b,d⟩ e
    exact d ((x a b).mp e)

end TLCA18.Tagged
