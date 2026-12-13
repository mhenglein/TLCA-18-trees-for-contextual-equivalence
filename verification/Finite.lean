import Interaction

/-! Bounded exceptions to normality cannot give the full beta theory. -/
namespace TLCA18.Finite
open Interaction T

variable {p q u v t : T} {n i j : Nat} {X : T → Prop}

def nodes : T → Nat
  | .var _ => 1
  | .lam b => nodes b + 1
  | .app a b => nodes a + nodes b + 1

def payload (i : Nat) := loop ⬝ pad i ident
def tag (i : Nat) := loop ⬝ payload i

theorem payloadClosed (i) : (payload i).Closed :=
  loop_closed.app (pad_closed (Mode.probes .weak).1 i)

theorem tagClosed (i) : (tag i).Closed := loop_closed.app (payloadClosed i)

theorem big (i) : nodes (payload i) = nodes loop + (nodes ident + i) + 1 := by
  have h : nodes (pad i ident) = nodes ident + i := by
    induction i with
    | zero => rfl
    | succ _ ih => rw [pad,nodes,ih,Nat.add_assoc]
  exact congrArg (fun k => nodes loop + k + 1) h

theorem fixedLoop (e : Par loop t) : t = loop := by
  have body {s} (d : Par (.var 0 ⬝ .var 0) s) : s = .var 0 ⬝ .var 0 := by
    cases d with | app a b => cases a; cases b; rfl
  have delta {s} (d : Par loopBody s) : s = loopBody := by
    cases d with | lam a => rw [body a]; rfl
  cases e with
  | app a b => rw [delta a,delta b]; rfl
  | beta a b => rw [body a,delta b]; rfl

theorem fixedTag (e : Par (tag i) t) : t = tag i := by
  have nf : Normal (pad i ident) := by
    clear e
    induction i with
    | zero => exact .lam (.var _)
    | succ _ ih => exact .lam ih
  cases e with
  | app a b =>
    cases b with
    | app c d => rw [fixedLoop a,fixedLoop c,nf.rigid d.red]; rfl

theorem fixedRed (e : Red (tag i) t) : t = tag i := by
  generalize eq : tag i = a at e ⊢
  induction e with
  | refl => rfl
  | step h _ ih => subst_vars; cases fixedTag h; exact ih rfl

/-- A mark relates two tags above the cutoff. There can be many copies. -/
inductive Mark (n : Nat) : T → T → Prop
  | var (i : Nat) : Mark n (.var i) (.var i)
  | lam {p q : T} : Mark n p q → Mark n (.lam p) (.lam q)
  | app {p q u v : T} : Mark n p q → Mark n u v → Mark n (p ⬝ u) (q ⬝ v)
  | swap {i j : Nat} : n ≤ i → n ≤ j → Mark n (tag i) (tag j)

theorem Mark.symm (h : Mark n p q) : Mark n q p := by
  induction h with
  | var => exact .var _
  | lam _ x => exact .lam x
  | app _ _ x y => exact .app x y
  | swap a b => exact .swap b a

theorem Mark.refl (n) (p : T) : Mark n p p := by
  induction p with
  | var => exact .var _
  | lam _ x => exact .lam x
  | app _ _ x y => exact .app x y

theorem Mark.ren (h : Mark n p q) (f) : Mark n (p.ren f) (q.ren f) := by
  induction h generalizing f with
  | var => exact .var _
  | lam _ x => exact .lam (x _)
  | app _ _ x y => exact .app (x _) (y _)
  | swap a b => rw [(tagClosed _).ren,(tagClosed _).ren]; exact .swap a b

theorem Mark.sub (h : Mark n p q) {s r : Nat → T} (e : ∀ k, Mark n (s k) (r k)) :
    Mark n (p.sub s) (q.sub r) := by
  induction h generalizing s r with
  | var => exact e _
  | lam _ x =>
    apply Mark.lam
    apply x
    intro k
    cases k with
    | zero => exact .var 0
    | succ k => exact (e k).ren _
  | app _ _ x y => exact .app (x e) (y e)
  | swap a b => rw [(tagClosed _).sub,(tagClosed _).sub]; exact .swap a b

theorem Mark.step (h : Mark n p q) (r : Par p u) : ∃ v, Par q v ∧ Mark n u v := by
  induction h generalizing u with
  | var => exact ⟨_,r,by cases r; exact .var _⟩
  | lam _ ih =>
    cases r with
    | lam d =>
      obtain ⟨_,a,b⟩ := ih d
      exact ⟨_,.lam a,.lam b⟩
  | app f _ left right =>
    cases r with
    | app a b =>
      obtain ⟨_,c,x⟩ := left a
      obtain ⟨_,d,y⟩ := right b
      exact ⟨_,.app c d,.app x y⟩
    | beta a b =>
      obtain ⟨_,c,x⟩ := left (.lam a)
      obtain ⟨_,d,y⟩ := right b
      cases f
      cases c with
      | lam z =>
        cases x with
        | lam w =>
          refine ⟨_,.beta z d,w.sub ?_⟩
          intro k
          cases k with
          | zero => exact y
          | succ => exact .var _
  | swap a b => rw [fixedTag r]; exact ⟨_,.refl _,.swap a b⟩

theorem Mark.red (h : Mark n p q) (r : Red p u) : ∃ v, Red q v ∧ Mark n u v := by
  induction r generalizing q with
  | refl => exact ⟨_,.refl,h⟩
  | step a _ ih =>
    obtain ⟨_,b,d⟩ := h.step a
    obtain ⟨_,k,e⟩ := ih d
    exact ⟨_,.step b k,e⟩

theorem Mark.root (h : Mark n p q) (a : Root p) : Root q := by
  intro t r
  obtain ⟨_,b,d⟩ := h.symm.red r
  obtain ⟨_,_,e⟩ := a _ b
  obtain ⟨_,k,g⟩ := d.symm.red e
  cases g with
  | app f _ => cases f; exact ⟨_,_,k⟩

def Bounded (n : Nat) (X : T → Prop) := ∀ t, X t → Normal t ∨ nodes t ≤ n

theorem Mark.agree (h : Mark n p q) (small : Normal p ∨ nodes p ≤ n) : p = q := by
  induction h with
  | var => rfl
  | lam _ ih =>
    apply congrArg T.lam
    rcases small with norm|le
    · cases norm with | lam d => exact ih (.inl d)
    · rw [nodes] at le; exact ih (.inr (by omega))
  | app _ _ l r =>
    rcases small with norm|le
    · cases norm with | app _ a b => rw [l (.inl a),r (.inl b)]
    · rw [nodes] at le; rw [l (.inr (by omega)),r (.inr (by omega))]
  | @swap i j a b =>
    rcases small with norm|le
    · exact ((loop_stack [payload i]).noWeak ⟨_,.refl,norm.weak⟩).elim
    · rw [tag,nodes,big] at le; omega

theorem Mark.active (bound : Bounded n X) (h : Mark n p q) (d : Active X p) : Active X q := by
  induction d generalizing q with
  | root r => exact .root (h.root r)
  | app _ x ih =>
    cases h with
    | app a b => exact .app (ih a) (b.agree (bound _ x) ▸ x)
    | @swap i j a b =>
      rcases bound _ x with norm|le
      · exact ((loop_stack [pad i ident]).noWeak ⟨_,.refl,norm.weak⟩).elim
      · rw [big] at le; omega

theorem Mark.move (bound : Bounded n X) (h : Mark n p q) : SA X p → SA X q := by
  rintro ⟨_,r,d⟩
  obtain ⟨_,e,g⟩ := h.red r
  exact ⟨_,e,g.active bound d⟩

theorem Mark.fill (h : Mark n p q) (C : Context) (σ) : Mark n (C.fill p σ) (C.fill q σ) := by
  induction C generalizing σ with
  | hole => exact h.ren _
  | bind _ _ ih => exact .lam (ih _)
  | left _ _ ih => exact .app (ih _) (.refl _ _)
  | right _ _ ih => exact .app (.refl _ _) (ih _)

theorem tailEq (bound : Bounded n X) (a : n ≤ i) (b : n ≤ j) :
    response (.active X) (tag i) = response (.active X) (tag j) := by
  apply (tlca18 _ _ _).mp
  intro C
  have h := (Mark.swap a b).fill C id
  exact ⟨h.move bound,h.symm.move bound⟩

theorem distinct (h : tag i ≋ tag j) : i = j := by
  obtain ⟨_,r,s⟩ := h
  have e := congrArg nodes ((fixedRed r).symm.trans (fixedRed s))
  simp only [tag,nodes,big] at e
  omega

theorem obstruction (n : Nat) :
    ∃ a b : T, a.Closed ∧ b.Closed ∧ ¬ (a ≋ b) ∧
      (∀ m : Mode, Plain m → response m a = response m b) ∧
      (∀ Y : T → Prop, Bounded n Y → response (.active Y) a = response (.active Y) b) :=
  ⟨tag n,tag (n+1),tagClosed _,tagClosed _,fun h => Nat.ne_of_lt (Nat.lt_succ_self _) (distinct h),
    fun _ h => same_four _ h (payloadClosed _) (payloadClosed _),
    fun _ h => tailEq h (Nat.le_refl _) (Nat.le_succ _)⟩

/-- The same pair defeats every subset of the normal forms plus a fixed exception list. -/
theorem exceptions (extra : List T) :
    ∃ a b : T, a.Closed ∧ b.Closed ∧ ¬ (a ≋ b) ∧
      (∀ m : Mode, Plain m → response m a = response m b) ∧
      (∀ Y : T → Prop, (∀ t, Y t → Normal t ∨ t ∈ extra) →
        response (.active Y) a = response (.active Y) b) := by
  have finite : ∃ n, ∀ t ∈ extra, nodes t ≤ n := by
    induction extra with
    | nil => exact ⟨0,by simp⟩
    | cons u l ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨max (nodes u) n,?_⟩
      intro t ht
      rcases List.mem_cons.mp ht with rfl|mem
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (h _ mem) (Nat.le_max_right _ _)
  obtain ⟨n,h⟩ := finite
  obtain ⟨a,b,c,d,k,g,r⟩ := obstruction n
  exact ⟨a,b,c,d,k,g,fun Y e => r Y fun t x => (e t x).imp_right (h t)⟩

end TLCA18.Finite
