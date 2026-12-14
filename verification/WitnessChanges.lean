import WitnessDegree

/-! The domain also has a sharp low bound in the relative finite
difference hierarchy. Each occupied row has at most two further
opportunities to change its nonemptiness answer. -/
namespace TLCA18.Witness
open Index Oracle Divergent

variable {i t u s p q k : Nat}

def occupied (t i : Nat) := dom (points (now t).2) i
def owns (t p i : Nat) := Live (reg t p) ∧ atRow (reg t p) = i
def turns (t p i : Nat) := acts t p ∧ owns t p i

theorem owns.inside (o : owns t p i) : i < (now t).1 :=
  o.2 ▸ ((sound t).ready p).inside o.1

theorem old_owner (h : t ≤ u) (b : i < (now t).1) (o : owns u p i) :
    owns t p i ∧ ph (reg t p) ≤ ph (reg u p) := by
  induction h with
  | refl => exact ⟨o,Nat.le_refl _⟩
  | @step n d ih =>
    have a : owns n p i ∧ ph (reg n p) ≤ ph (reg (n+1) p) := by
      rcases cases_step n with h|⟨q,v,c,h,w⟩
      · have y : reg (n+1) p = reg n p := by unfold reg; rw [run_step n,h,apply_rest]
        rw [owns,y] at o
        exact ⟨o,by rw [y]; exact Nat.le_refl _⟩
      · rcases Nat.lt_trichotomy p q with r|rfl|r
        · have y : reg (n+1) p = reg n p := by
            unfold reg; rw [run_step n,h,apply_fire,slot_prev r]
          rw [owns,y] at o
          exact ⟨o,by rw [y]; exact Nat.le_refl _⟩
        · have a := step_action (fired h).1
          have g : i < (now n).1 := Nat.lt_of_lt_of_le b (monotone_cut d)
          rcases a.origin o.1 with f|⟨f,l⟩
          · exact (Nat.not_le_of_lt g (o.2 ▸ f)).elim
          · exact ⟨⟨f,l.symm.trans o.2⟩,Nat.le_of_lt a.progress⟩
        · have y : reg (n+1) p = idle :=
            slot_out (by rw [length_after (fired h).1]; exact r)
          simp [owns,y,Live,ph,idle] at o
    obtain ⟨v,x⟩ := ih a.1
    exact ⟨v,Nat.le_trans x a.2⟩

theorem touched (b : i < (now t).1) (h : t ≤ u)
    (d : ¬ (occupied t i ↔ occupied u i)) : ∃ s p, t ≤ s ∧ s < u ∧ turns s p i := by
  apply Classical.byContradiction
  intro none
  apply d
  clear d
  induction h with
  | refl => rfl
  | @step n a ih =>
    have v : i < (now n).1 := Nat.lt_of_lt_of_le b (monotone_cut a)
    apply Iff.trans (ih (by
      rintro ⟨j,p,e,g,k⟩
      exact none ⟨j,p,e,Nat.lt_succ_of_lt g,k⟩))
    rcases cases_step n with r|⟨p,_,_,r,_⟩
    · simp [occupied,now,run_step n,r]
    · have x := (fired r).1
      exact ((step_action x).frame i v
        (fun k f => none ⟨n,p,a,Nat.lt_succ_self _,x,k,f.symm⟩)).1

theorem still_live (a : acts t p) (g : Live (reg t p)) (v : Live (reg (t+1) p)) :
    ph (reg t p) = 1 := by
  have x := (step_action a).progress
  rcases g with y|y|y
  · exact y
  · rcases alternative a with f|f|f
    · have q := f.2.2
      simp [parent,y] at q
      split at q
      · rw [(fired q).2.1] at v
        simp [Live,ph,done] at v
      · simp [acts,q,rest] at a
    · obtain ⟨_,_,_,_,q⟩ := f
      rw [(fired q).2.1] at v
      simp [Live,ph,done] at v
    · have := f.2.2.1; omega
  · unfold Live at v
    omega

theorem two_turns (x : turns t p i) (y : turns u q i) (d : t < u) :
    ph (reg t p) = 1 ∧ 1 < ph (reg u q) := by
  have b := x.2.inside
  have z := (old_owner (Nat.le_of_lt d) b y.2).1
  have e : p = q := by
    rcases Nat.lt_trichotomy p q with lt|eq|gt
    · exact ((sound t).apart _ _ lt x.2.1 z.1 (x.2.2.trans z.2.symm)).elim
    · exact eq
    · exact ((sound t).apart _ _ gt z.1 x.2.1 (z.2.trans x.2.2.symm)).elim
  subst q
  obtain ⟨o,k⟩ := old_owner (show t+1 ≤ u from d) (Nat.lt_of_lt_of_le b (wider t)) y.2
  have g := still_live x.1 x.2.1 o.1
  have a := (step_action x.1).progress
  exact ⟨g,by omega⟩

theorem returned (x : occupied s i) (y : ¬ occupied t i) (z : occupied u i)
    (a : s ≤ t) (b : t ≤ u) (w : u ≤ k) : occupied k i := by
  obtain ⟨j,g⟩ := x
  have h : i < (now s).1 := ((sound s).good.cell g).1
  apply Classical.byContradiction
  intro no
  obtain ⟨r,p,_,f,l⟩ := touched h a (fun eq => y (eq.mp ⟨j,g⟩))
  obtain ⟨r',p',d',f',l'⟩ := touched (Nat.lt_of_lt_of_le h (monotone_cut a)) b
    (fun eq => y (eq.mpr z))
  obtain ⟨r'',p'',d'',_,l''⟩ := touched
    (Nat.lt_of_lt_of_le h (monotone_cut (Nat.le_trans a b))) w (fun eq => no (eq.mp z))
  have t₁ := (two_turns l l' (by omega)).2
  have t₂ := (two_turns l' l'' (by omega)).1
  omega

theorem row_limit : dom table i ↔ ∃ t, ∀ u, t ≤ u → occupied u i := by
  constructor
  · rintro ⟨j,g⟩
    obtain ⟨t,a⟩ := g.1
    exact ⟨t,fun u d => ⟨j,stays g a d⟩⟩
  · rintro ⟨t,d⟩
    have b : i < (now t).1 := by
      obtain ⟨j,g⟩ := d t (Nat.le_refl _)
      exact ((sound t).good.cell g).1
    obtain ⟨s,k,h,l⟩ := final_reset ((run t).2.length+1) t (Nat.le_succ _)
    exact (Near.has (limit l h) i (Nat.lt_of_lt_of_le b (monotone_cut k))).mp (d s k)

def rose (i : Nat) := ∃ s, occupied s i
def fell (i : Nat) := ∃ s t, s ≤ t ∧ occupied s i ∧ ¬ occupied t i
def roseAgain (i : Nat) := ∃ s t u, s ≤ t ∧ t ≤ u ∧
    occupied s i ∧ ¬ occupied t i ∧ occupied u i

theorem three (i) : dom table i ↔ (rose i ∧ ¬ fell i) ∨ roseAgain i := by
  rw [row_limit]
  constructor
  · rintro ⟨u,f⟩
    by_cases y : fell i
    · obtain ⟨s,t,a,x,b⟩ := y
      exact .inr ⟨s,t,max u t,a,Nat.le_max_right _ _,x,b,f _ (Nat.le_max_left _ _)⟩
    · exact .inl ⟨⟨u,f u (Nat.le_refl _)⟩,y⟩
  · rintro (⟨⟨s,x⟩,y⟩|⟨s,t,u,a,b,x,y,z⟩)
    · exact ⟨s,fun t h => Classical.byContradiction fun g => y ⟨s,t,h,x,g⟩⟩
    · exact ⟨u,fun _ h => returned x y z a b h⟩

end TLCA18.Witness
