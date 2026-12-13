import Simulation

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

theorem fixedLoop (e : Par loop t) : t = loop := Simulation.fixedLoop e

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

/-- Arbitrary choices above the cutoff, including different indices
    at different occurrences. -/
inductive Large (n : Nat) : T → Prop
  | index {i : Nat} : n ≤ i → Large n (payload i)

theorem largeSafe (n) : Simulation.Safe True (Large n) where
  closed _ _ h := by cases h; exact payloadClosed _
  step h r := by
    cases h with
    | index b =>
      have k := fixedTag (.app (.refl loop) r)
      rw [(T.app.inj k).2]
      exact .index b

abbrev Mark (n : Nat) := Simulation.Link True True (Large n) (Large n)

theorem Mark.swap (a : n ≤ i) (b : n ≤ j) : Mark n (tag i) (tag j) :=
  .mark trivial trivial (.index a) (.index b)

theorem Mark.refl (n) (p : T) : Mark n p p :=
  Simulation.Link.refl p

theorem Mark.symm (h : Mark n p q) : Mark n q p :=
  Simulation.Link.symm h

theorem Mark.ren (h : Mark n p q) (f) : Mark n (p.ren f) (q.ren f) :=
  Simulation.Link.ren (largeSafe _) (largeSafe _) h f

theorem Mark.sub (h : Mark n p q) {s r : Nat → T} (e : ∀ k, Mark n (s k) (r k)) :
    Mark n (p.sub s) (q.sub r) :=
  Simulation.Link.sub (largeSafe _) (largeSafe _) h e

theorem Mark.fill (h : Mark n p q) (C : Context) (σ) : Mark n (C.fill p σ) (C.fill q σ) :=
  Simulation.Link.fill (largeSafe _) (largeSafe _) h C σ

theorem Mark.step (h : Mark n p q) (r : Par p u) : ∃ v, Par q v ∧ Mark n u v :=
  Simulation.Link.step (largeSafe _) (largeSafe _) h r

theorem Mark.red (h : Mark n p q) (r : Red p u) : ∃ v, Red q v ∧ Mark n u v :=
  Simulation.Link.red (largeSafe _) (largeSafe _) h r

theorem Mark.root (h : Mark n p q) (a : Root p) : Root q :=
  Simulation.Link.root (largeSafe _) (largeSafe _) h a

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
  | mark _ _ a _ =>
    rcases a with @⟨i,a⟩
    rcases small with norm|le
    · exact ((loop_stack [payload i]).noWeak ⟨_,.refl,norm.weak⟩).elim
    · rw [nodes,big] at le; omega

theorem Mark.active (bound : Bounded n X) (h : Mark n p q) (d : Active X p) : Active X q := by
  induction d generalizing q with
  | root r => exact .root (h.root r)
  | app _ x ih =>
    cases h with
    | app a b => exact .app (ih a) (Mark.agree b (bound _ x) ▸ x)
    | mark _ _ a _ =>
      rcases a with @⟨i,a⟩
      rcases bound _ x with norm|le
      · exact ((loop_stack [pad i ident]).noWeak ⟨_,.refl,norm.weak⟩).elim
      · rw [big] at le; omega

theorem Mark.move (bound : Bounded n X) (h : Mark n p q) : SA X p → SA X q := by
  rintro ⟨_,r,d⟩
  obtain ⟨_,e,g⟩ := h.red r
  exact ⟨_,e,g.active bound d⟩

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
