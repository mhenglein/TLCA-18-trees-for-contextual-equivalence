import Labels

/-! Any compositional membership summary for a recovering set has to remember
    every closed normal form. One literal comparison at fixed paths suffices. -/
namespace TLCA18.Recognition
open Interaction T Classification Labels

structure Machine (S : Type) where
  var : Nat → S
  lam : S → S
  app : S → S → S
  accept : S → Prop

def Machine.run {S} (d : Machine S) : T → S
  | .var i => d.var i
  | .lam p => d.lam (d.run p)
  | .app p q => d.app (d.run p) (d.run q)

def Machine.language {S} (d : Machine S) (p : T) := d.accept (d.run p)

variable {S : Type} {A B p q t : T}

theorem editState (d : Machine S) (a : Normal A) (e : d.run A = d.run B)
    (r : Edit A B p q) : d.run p = d.run q := by
  induction r with
  | var => rfl
  | lam _ ih => exact congrArg d.lam ih
  | app _ _ l r => rw [Machine.run, Machine.run, l, r]
  | replace k => rw [a.rigid k,e]

theorem noEscapeState (d : Machine S) (a : Normal A) (e : d.run A = d.run B) :
    ¬ Escapes d.language A B := by
  rintro ⟨_,_,x,r,miss⟩
  apply miss
  exact ⟨_,.refl,show d.accept _ from editState d a e r ▸ (show d.accept _ from x)⟩

theorem distinguish (d : Machine S) (h : Recovers d.language)
    (a : A.Closed) (b : B.Closed) (na : Normal A) (nb : Normal B)
    (e : d.run A = d.run B) : A = B := by
  apply Classical.byContradiction
  intro ne
  have disjoint : ¬ (A ≋ B) := by
    rintro ⟨_,r,s⟩
    exact ne ((na.rigid r).symm.trans (nb.rigid s))
  exact (h.separates a b disjoint).elim (noEscapeState d na e) (noEscapeState d nb e.symm)

theorem injectNumerals (d : Machine S) (h : Recovers d.language) {i j}
    (e : d.run (numeral i) = d.run (numeral j)) : i = j := by
  have g := distinguish d h (numeralClosed i) (numeralClosed j)
    (numeralNormal i) (numeralNormal j) e
  exact (readIndex i).symm.trans ((congrArg index g).trans (readIndex j))

/-- An injective sequence eventually leaves every finite list of states. -/
theorem outside (f : Nat → S) (inj : ∀ {i j}, f i = f j → i = j) (states : List S) :
    ∃ n, ∀ i, f i ∈ states → i < n := by
  induction states with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨k,h⟩ := ih
    by_cases hit : ∃ j, f j = a
    · obtain ⟨j,rfl⟩ := hit
      refine ⟨max k (j+1),fun i m => ?_⟩
      rcases List.mem_cons.mp m with e|g
      · exact Nat.lt_of_lt_of_le (inj e ▸ Nat.lt_succ_self j) (Nat.le_max_right _ _)
      · exact Nat.lt_of_lt_of_le (h _ g) (Nat.le_max_left _ _)
    · refine ⟨k,fun i m => ?_⟩
      exact (List.mem_cons.mp m).elim (fun e => (hit ⟨i,e⟩).elim) (h i)

theorem noFinite (d : Machine S) (states : List S) (cover : ∀ p, d.run p ∈ states) :
    ¬ Recovers d.language := by
  intro h
  obtain ⟨n,bound⟩ := outside (fun i => d.run (numeral i)) (injectNumerals d h) states
  exact Nat.lt_irrefl n (bound n (cover _))

/-- Compare the subtrees at left-right and right. The head is a fixed free
    variable. The two subtrees may be open. No scope check is needed. -/
def check : T → Bool
  | .app (.app (.var 0) a) b => decide (a = b)
  | _ => false

def accepts (p : T) := check p = true

def frame (a b : T) := .var 0 ⬝ a ⬝ b

theorem acceptFrame : accepts (frame p q) ↔ p = q := by
  simp [accepts,check,frame]

theorem parse (h : accepts p) : ∃ a, p = frame a a := by
  unfold accepts check at h
  split at h
  · rename_i a b
    obtain rfl := of_decide_eq_true h
    exact ⟨_,rfl⟩
  · contradiction

theorem reduceFrame (r : Red (frame p q) t) :
    ∃ a b, t = frame a b ∧ Red p a ∧ Red q b := by
  obtain ⟨_,b,rfl,g,k⟩ := r.app_inv (Neutral.app (.var 0)).noLam
  obtain ⟨a,rfl,l⟩ := g.var_app_inv
  exact ⟨a,b,rfl,l,k⟩

theorem readFrame : Reaches accepts (frame p q) ↔ p ≋ q := by
  constructor
  · rintro ⟨_,r,x⟩
    obtain ⟨a,b,rfl,g,k⟩ := reduceFrame r
    obtain rfl := acceptFrame.mp x
    exact ⟨_,g,k⟩
  · rintro ⟨_,g,k⟩
    exact ⟨_,(g.right (.var 0)).app k,acceptFrame.mpr rfl⟩

theorem oneComparison : Recovers accepts := by
  apply (classify _).mpr
  constructor
  · intro p q x r
    obtain ⟨_,rfl⟩ := parse x
    obtain ⟨_,_,rfl,g,k⟩ := reduceFrame r
    exact readFrame.mpr (g.eqv.symm.trans k.eqv)
  · intro A B _ _ ne
    exact .inl ⟨frame A A,frame A B,acceptFrame.mpr rfl,
      .app (.refl _) (.replace .refl),fun h => ne (readFrame.mp h)⟩

end TLCA18.Recognition
