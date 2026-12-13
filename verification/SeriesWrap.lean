import SeriesFrame

/-! A closed tape can be replaced inside a literal syntactic frame,
even when the surrounding observation captures free variables of
other subterms. The argument uses closedness only at the tape. -/
namespace TLCA18.Series
open Interaction T Index Ber Degree

private theorem renameFrames (l : Frames) (σ : Nat → Nat) :
    ∃ r : Frames, ∀ p, T.Closed p → (lit l p).ren σ = lit r p := by
  induction l generalizing σ with
  | nil => exact ⟨[],fun p c => c.ren σ⟩
  | cons k l ih =>
    rcases k with ⟨_ | _ | j,u⟩
    · obtain ⟨r,h⟩ := ih σ
      exact ⟨(0,u.ren σ)::r,fun p c => congrArg (· ⬝ u.ren σ) (h p c)⟩
    · obtain ⟨r,h⟩ := ih σ
      exact ⟨(1,u.ren σ)::r,fun p c => congrArg (u.ren σ ⬝ ·) (h p c)⟩
    · obtain ⟨r,h⟩ := ih (upRen σ)
      exact ⟨(2,u)::r,fun p c => congrArg T.lam (h p c)⟩

theorem surroundEq {w : System} {p q : T} (x : p.Closed) (y : q.Closed) (d : EqX w p q)
    (l : Frames) : EqX w (lit l p) (lit l q) := by
  have e := (named_equiv (.active (parameter w))).mp d
  apply (named_equiv (.active (parameter w))).mpr
  intro C
  obtain ⟨r,rfl⟩ := covers C
  obtain ⟨u,h⟩ := renameFrames l (capture r id)
  have g := e (context (r ++ u))
  rw [plugging,plugging,x.ren,y.ren,List.foldr_append,List.foldr_append] at g
  rw [plugging,plugging,h p x,h q y]
  exact g

def Safe (w : System) (g : Gate) := ∀ i k, g (pair i k) = true →
  (w.tape 0 i k).Closed ∧ (w.tape 1 i k).Closed ∧ EqX w (w.tape 0 i k) (w.tape 1 i k)

theorem swapEq {w : System} {g : Gate} {e : Edge} (h : Safe w g)
    (d : g (a e) = true) (v : exchange w e = true) : EqX w (src e) (dst e) := by
  obtain ⟨x,y,m⟩ := h (L (a e)) (R (a e)) (by simpa using d)
  have r := surroundEq x y m e.2.2.2.2.2
  simp only [exchange,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at v
  rcases v with ⟨u,v⟩|⟨u,v⟩
  · rw [u,v]; exact r
  · rw [u,v]; exact fun C => (r C).symm

end TLCA18.Series
