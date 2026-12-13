import Complexity

/-! Encode a family of compatible equivalences by a single Boolean test.
    A failed guess makes all payloads acceptable, after a finite delay. -/
namespace TLCA18.Levels
open Interaction T Universal Classification Complexity

abbrev Table := Nat → T → T → Nat → Bool

/-- A relation at each level, with a Boolean enumeration of positive facts. -/
structure Tests where
  out : Table
  rel : Nat → T → T → Prop
  reads : ∀ {i p q}, rel i p q ↔ ∃ k, out i p q k = true
  beta : ∀ {i p q}, p ≋ q → rel i p q
  sym : ∀ {i p q}, rel i p q → rel i q p
  chain : ∀ {i p q t}, rel i p q → rel i q t → rel i p t
  lam : ∀ {i p q}, rel i p q → rel i (.lam p) (.lam q)
  app : ∀ {i p q u v}, rel i p q → rel i u v → rel i (p ⬝ u) (q ⬝ v)
  detect : ∀ {p q}, ¬ (p ≋ q) → ∃ i, ¬ rel i p q
  miss : ∀ n, ∃ A B : T, A.Closed ∧ B.Closed ∧ ¬ (A ≋ B) ∧
    ∀ i, i < n → rel i (loop ⬝ A) (loop ⬝ B)

abbrev Input := Nat → Nat → Nat → Bool
def TrueRows (f : Input) := ∀ r, ∃ s, ∀ t, f r s t = true

/-- j bounds the guesses for all rows up to i. k bounds counterexamples. -/
def bad (f : Input) (i j k : Nat) : Bool :=
  (List.range (i+1)).any fun r =>
    (List.range (j+1)).all fun s =>
      (List.range (k+1)).any fun t => !(f r s t)

def Good (f : Input) (i j : Nat) :=
  ∀ r, r ≤ i → ∃ s, s ≤ j ∧ ∀ t, f r s t = true

variable {i j k n : Nat} {A B p q t : T} {f : Input} {d : Tests}

theorem bound {P : Nat → Nat → Prop} (g : ∀ r, r ≤ i → ∃ s, P r s) :
    ∃ j, ∀ r, r ≤ i → ∃ s, s ≤ j ∧ P r s := by
  induction i with
  | zero =>
    obtain ⟨s,h⟩ := g 0 (Nat.le_refl _)
    exact ⟨s,fun r le => ⟨s,Nat.le_refl _,by rwa [Nat.eq_zero_of_le_zero le]⟩⟩
  | succ i ih =>
    obtain ⟨j,h⟩ := ih (fun r le => g r (Nat.le_succ_of_le le))
    obtain ⟨s,k⟩ := g (i+1) (Nat.le_refl _)
    refine ⟨max j s,fun r le => ?_⟩
    rcases Nat.eq_or_lt_of_le le with e|b
    · exact ⟨s,Nat.le_max_right _ _,e.symm ▸ k⟩
    · obtain ⟨v,l,a⟩ := h r (Nat.le_of_lt_succ b)
      exact ⟨v,Nat.le_trans l (Nat.le_max_left _ _),a⟩

theorem guesses (h : TrueRows f) (i : Nat) : ∃ j, Good f i j :=
  bound (P := fun r s => ∀ t, f r s t = true) (fun r _ => h r)

theorem failed : ¬ Good f i j ↔ ∃ k, bad f i j k = true := by
  simp only [bad,List.any_eq_true,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,
    Bool.not_eq_true']
  constructor
  · intro h
    have : ∃ r, r ≤ i ∧ ¬ ∃ s, s ≤ j ∧ ∀ t, f r s t = true := by
      apply Classical.byContradiction
      exact fun a => h (fun r l => Classical.byContradiction fun k => a ⟨r,l,k⟩)
    obtain ⟨r,l,u⟩ := this
    have all : ∀ s, s ≤ j → ∃ t, f r s t = false := by
      intro s b
      apply Classical.byContradiction
      exact fun m => u ⟨s,b,fun t => Classical.byContradiction fun z => m ⟨t,Bool.eq_false_iff.mpr z⟩⟩
    obtain ⟨k,v⟩ := bound all
    exact ⟨k,r,l,v⟩
  · rintro ⟨_,r,l,h⟩ g
    obtain ⟨s,b,e⟩ := g r l
    obtain ⟨t,_,a⟩ := h s b
    exact Bool.false_ne_true (a.symm.trans (e t))

def frame (i j k : Nat) (p q : T) := .var i ⬝ .var j ⬝ clock k ⬝ p ⬝ q

def check (out : Table) (f : Input) : T → Bool
  | .app (.app (.app (.app (.var i) (.var j)) c) p) q =>
    decide (c = clock (ticks c)) &&
      (List.range (ticks c + 1)).any (fun l => out i p q l || bad f i j l)
  | _ => false

def target (d : Tests) (f : Input) (p : T) := check d.out f p = true

theorem parse (h : target d f t) : ∃ i j k p q, t = frame i j k p q := by
  unfold target check at h
  split at h
  · rename_i i j c p q
    obtain ⟨a,_⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨i,j,ticks c,p,q,by rw [frame,← of_decide_eq_true a]⟩
  · contradiction

theorem membership : target d f (frame i j k p q) ↔
    ∃ l, l ≤ k ∧ (d.out i p q l = true ∨ bad f i j l = true) := by
  simp [target,check,frame,readTicks,List.any_eq_true,Nat.lt_succ_iff]

theorem reduce (r : Red (frame i j k p q) t) :
    ∃ m u v, t = frame i j m u v ∧ Red p u ∧ Red q v := by
  obtain ⟨_,v,rfl,s,b⟩ := r.app_inv (Neutral.app (.app (.app (.var i)))).noLam
  obtain ⟨_,u,rfl,s,a⟩ := s.app_inv (Neutral.app (.app (.var i))).noLam
  obtain ⟨_,c,rfl,s,h⟩ := s.app_inv (Neutral.app (.var i)).noLam
  obtain ⟨z,rfl,g⟩ := s.var_app_inv
  obtain rfl := (Normal.var _).rigid g
  obtain ⟨m,_,rfl⟩ := clockRed h
  exact ⟨m,u,v,rfl,a,b⟩

theorem tag : Reaches (target d f) (frame i j k p q) ↔
    d.rel i p q ∨ ¬ Good f i j := by
  constructor
  · rintro ⟨_,r,h⟩
    obtain ⟨_,_,_,rfl,a,b⟩ := reduce r
    obtain ⟨l,_,g|g⟩ := membership.mp h
    · exact .inl (d.chain (d.beta a.eqv)
        (d.chain (d.reads.mpr ⟨l,g⟩) (d.beta b.eqv.symm)))
    · exact .inr (failed.mpr ⟨_,g⟩)
  · intro h
    have e : ∃ l, d.out i p q l = true ∨ bad f i j l = true := by
      rcases h with a|b
      · obtain ⟨l,g⟩ := d.reads.mp a
        exact ⟨l,.inl g⟩
      · obtain ⟨l,g⟩ := failed.mp b
        exact ⟨l,.inr g⟩
    obtain ⟨l,g⟩ := e
    exact ⟨frame i j (max k l) p q,((advance (Nat.le_max_left k l)).right _).left _ |>.left _,
      membership.mpr ⟨l,Nat.le_max_right _ _,g⟩⟩

theorem returning (d : Tests) (f : Input) : Returns (target d f) := by
  intro x y h r
  obtain ⟨_,_,_,_,_,rfl⟩ := parse h
  obtain ⟨_,_,_,rfl,a,b⟩ := reduce r
  exact tag.mpr ((tag.mp ⟨_,.refl,h⟩).imp_left
    fun g => d.chain (d.beta a.eqv.symm) (d.chain g (d.beta b.eqv)))

theorem positive (h : TrueRows f) (d : Tests) : Recovers (target d f) := by
  refine (classify _).mpr ⟨returning _ _,?_⟩
  intro A B _ _ ne
  obtain ⟨i,x⟩ := d.detect ne
  obtain ⟨j,g⟩ := guesses h i
  obtain ⟨k,y⟩ := d.reads.mp (d.beta (i := i) (.refl A))
  exact .inl ⟨frame i j k A A,frame i j k A B,
    membership.mpr ⟨k,Nat.le_refl _,.inl y⟩, .app (.refl _) (.replace .refl),
    fun r => (tag.mp r).elim x (fun b => b g)⟩

/-! The shape and both tags of a frame survive any edit of a guarded
    argument. The clock has no subterm of the form Ω a. -/

theorem traced (h : d.rel i (loop ⬝ A) (loop ⬝ B)) (e : Trace A B p q) :
    d.rel i p q := by
  induction e with
  | var => exact d.beta (.refl _)
  | lam _ ih => exact d.lam ih
  | app _ _ l r => exact d.app l r
  | mark _ _ a b =>
    exact d.chain (d.beta ((a.right loop).eqv.symm)) (d.chain h (d.beta (b.right loop).eqv))

theorem parts {u : T} (e : Trace A B (p ⬝ q) u) (h : p ≠ loop) :
    ∃ v w, u = v ⬝ w ∧ Trace A B p v ∧ Trace A B q w := by
  cases e with
  | app a b => exact ⟨_,_,rfl,a,b⟩
  | mark => exact (h rfl).elim

theorem still (e : Trace A B p q) (n : Normal p) : q = p := by
  induction e with
  | var => rfl
  | lam _ ih => cases n with | lam h => rw [ih h]
  | app _ _ l r => cases n with | app _ a b => rw [l a,r b]
  | mark =>
    exact ((loop_stack [_]).noWeak ⟨_,.refl,n.weak⟩).elim

theorem sameClock (e : Trace A B (clock k) q) : q = clock k := by
  induction k generalizing q with
  | zero =>
    change Trace _ _ (beastBody ⬝ beastBody) q at e
    have n : Normal beastBody := .lam (.lam (.app (.var _) (.var _) (.var _)))
    obtain ⟨_,_,rfl,l,r⟩ := parts e (by intro h; cases h)
    rw [still l n, still r n]
    rfl
  | succ k ih =>
    change Trace _ _ (.lam (clock k)) q at e
    cases e with
    | lam g => exact congrArg T.lam (ih g)

theorem sameFrame (e : Trace A B (frame i j k p q) t) :
    ∃ u v, t = frame i j k u v ∧ Trace A B p u ∧ Trace A B q v := by
  obtain ⟨_,v,rfl,s,b⟩ := parts e (by intro h; cases h)
  obtain ⟨_,u,rfl,s,a⟩ := parts s (by intro h; cases h)
  obtain ⟨_,_,rfl,s,c⟩ := parts s (by intro h; cases h)
  rw [sameClock c, still s (.app (.var _) (.var _) (.var _))]
  exact ⟨u,v,rfl,a,b⟩

theorem hidden (a : A.Closed) (b : B.Closed)
    (h : ∀ i j, Good f i j → d.rel i (loop ⬝ A) (loop ⬝ B)) :
    ¬ Escapes (target d f) (loop ⬝ A) (loop ⬝ B) := by
  rintro ⟨_,_,x,e,miss⟩
  obtain ⟨i,j,_,_,_,rfl⟩ := parse x
  obtain ⟨_,_,rfl,l,r⟩ := sameFrame (guarded a b e)
  apply miss
  apply tag.mpr
  by_cases g : Good f i j
  · have z := h i j g
    have y := (tag.mp ⟨_,.refl,x⟩).resolve_right (fun bad => bad g)
    exact .inl (d.chain (d.sym (traced z l)) (d.chain y (traced z r)))
  · exact .inr g

theorem lower (d : Tests) (f : Input) : Recovers (target d f) ↔ TrueRows f := by
  refine ⟨fun h n => ?_,fun g => positive g d⟩
  apply Classical.byContradiction
  intro fail
  obtain ⟨A,B,a,b,ne,all⟩ := d.miss n
  have e : ∀ i j, Good f i j → d.rel i (loop ⬝ A) (loop ⬝ B) := by
    intro i j g
    apply all
    apply Nat.lt_of_not_ge
    intro k
    obtain ⟨s,_,x⟩ := g n k
    exact fail ⟨s,x⟩
  exact (h.separates (loop_closed.app a) (loop_closed.app b) (ne ∘ unloop)).elim
    (hidden a b e) (hidden b a (fun i j g => d.sym (e i j g)))

end TLCA18.Levels
