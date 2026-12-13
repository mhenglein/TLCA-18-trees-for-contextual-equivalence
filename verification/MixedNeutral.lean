import MixedSearch

/-! A term with a variable at its head can realize the closed rejection
test by substitution. A fixed divergent term has an enumerable profile. -/
namespace TLCA18.Mixed
open Interaction T Index Oracle Divergent

variable {p q : T} {X : T → Prop}

theorem profileCost (d : Ber.Enumerable X) (b : ¬ Weak p)
    {w : Nat → List Nat} (a : P w) :
    CE zero (fun n => SA X (p.sub (subst (w n)))) := by
  apply ce_iff.mpr
  by_cases h : ∃ l, Floor p l
  · obtain ⟨l,g⟩ := h
    exact (passCost d (P.const l) a).congr (fun n => (onList g _).symm)
  · apply (basic (P.const false)).congr
    intro n
    exact ⟨by simp,fun e => by
      obtain ⟨l,g,_⟩ := (onSomeList b _).mp e
      exact (h ⟨l,g⟩).elim⟩

theorem neutralShape (h : Neutral q) : ∃ i l, q = spine (.var i) l := by
  induction h with
  | var i => exact ⟨i,[],rfl⟩
  | @app p a _ ih =>
    obtain ⟨i,l,rfl⟩ := ih
    exact ⟨i,l ++ [a],by rw [spine_append]; rfl⟩

theorem place {t : Nat → T} (a : P t) (i : Nat) :
    ∃ w : Nat → List Nat, P w ∧ ∀ n, subst (w n) i = t n := by
  induction i with
  | zero => exact ⟨_,a.encode.cons (P.const []),by simp [subst,lookup,Index.recover]⟩
  | succ i ih =>
    obtain ⟨w,p,h⟩ := ih
    exact ⟨_,(P.const 0).cons p,by simpa [subst,lookup] using h⟩

theorem separatesNeutral (d : Ber.Enumerable X) (b : ¬ Weak p)
    (e : Reaches Neutral q) : ¬ NamedEquiv (SA X) p q := by
  intro same
  obtain ⟨u,r,z⟩ := e
  obtain ⟨i,args,rfl⟩ := neutralShape z
  obtain ⟨l,y,_⟩ := r.head_neutral
  obtain ⟨t,a,k⟩ := rejectFamily
  obtain ⟨w,v,wt⟩ := place (Ber.padP.comp (a.mk (P.const l.length))) i
  have cmp (n) : SA X (p.sub (subst (w n))) ↔ ¬ first n := by
    have g := y.sub (subst (w n))
    rw [spine_sub,sub,wt] at g
    have run := pad_run (k n).1 (l.map (fun u => u.sub (subst (w n))))
    rw [List.length_map] at run
    exact ((necessary same).2 _).trans ((sa_head (g.trans run)).trans ((k n).2 X))
  exact (jumpStrict zero).2 ⟨jumpCE zero,
    ce_iff.mpr ((ce_iff.mp (profileCost d b v)).congr cmp)⟩

end TLCA18.Mixed
