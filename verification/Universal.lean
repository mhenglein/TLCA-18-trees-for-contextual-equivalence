import Interaction

/-! Fixed target sets for Peng's relative strong activity. -/
namespace TLCA18.Universal
open Interaction T

variable {a b t M N : T} {X : T → Prop}

def pair (a b : T) := lam (.var 0 ⬝ a ⬝ b)

/-- A finite syntax check. Only closed payloads are accepted. -/
def accepts (f : T → T) : T → Bool
  | .lam (.app (.app (.var 0) a) b) => decide (width b = 0 ∧ a = f b)
  | _ => false

def target (f : T → T) (t : T) := accepts f t = true

theorem shape (f : T → T) (h : target f t) :
    ∃ b, b.Closed ∧ t = pair (f b) b := by
  unfold target accepts at h
  split at h
  · rename_i a b
    simp at h
    exact ⟨b,scope_width (Nat.le_of_eq h.1),by rw [h.2]; rfl⟩
  · contradiction

theorem width_le {n} (h : t.Scoped n) : width t ≤ n := by
  induction t generalizing n with
  | var => exact h
  | lam _ ih => have := ih h; rw [width]; omega
  | app _ _ l r => exact Nat.max_le.mpr ⟨l h.1, r h.2⟩

theorem hit (f : T → T) (h : b.Closed) : target f (pair (f b) b) := by
  have w : width b = 0 := Nat.eq_zero_of_le_zero (width_le h)
  simp [target,pair,accepts,w]

theorem pairRed (r : Red a b) (s : Red M N) : Red (pair a M) (pair b N) :=
  ((r.right (.var 0)).app s).lam

theorem unpair (r : Red (pair a b) t) :
    ∃ u v, t = pair u v ∧ Red a u ∧ Red b v := by
  obtain ⟨_,rfl,k⟩ := r.lam_inv
  obtain ⟨_,v,rfl,d,e⟩ := k.app_inv (Neutral.app (.var 0)).noLam
  obtain ⟨u,rfl,g⟩ := d.var_app_inv
  exact ⟨u,v,rfl,g,e⟩

theorem padScope {n k} (h : t.Scoped (k+n)) : (pad n t).Scoped k := by
  induction n generalizing k with
  | zero => exact h
  | succ n ih => exact ih (k := k+1) (by rwa [show k+1+n = k+n.succ by omega])

theorem unpad {n} (r : Red (pad n a) (pad n b)) : Red a b := by
  induction n with
  | zero => exact r
  | succ n ih =>
    obtain ⟨_,e,d⟩ := r.lam_inv
    cases e
    exact ih d

theorem unpadJoin {n} (k : pad n a ≋ pad n b) : a ≋ b := by
  induction n with
  | zero => exact k
  | succ n ih =>
    obtain ⟨_,x,y⟩ := k
    obtain ⟨_,rfl,u⟩ := x.lam_inv
    obtain ⟨_,e,v⟩ := y.lam_inv
    cases e
    exact ih ⟨_,u,v⟩

/-- The indexed helper is translated to ordinary named contexts by named_order. -/
def probe (n : Nat) (key : T) : Context :=
  .right loop (.bind 0 (.right (.var 0 ⬝ key) (wrap n)))

theorem test (f : T → T) (h : NamedBelow (SA (target f)) M N) :
    ∃ n, Reaches (target f) (pair (f (pad n M)) (pad n N)) := by
  let n := max (width M) (width N)
  have m : M.Scoped n := scope_width (Nat.le_max_left _ _)
  have k : N.Scoped n := scope_width (Nat.le_max_right _ _)
  have e := (named_order (P := SA (target f)) sa_head).mp h (probe n (f (pad n M)))
  simp only [probe,Context.fill,wrap_eq m,wrap_eq k,channel] at e
  exact ⟨n,e ⟨_,.refl,hit f (padScope (by simpa using m))⟩⟩

/-- Keep variables and lambdas. Wrap every application in an inert pair. -/
def freeze : T → T
  | .var i => .var i
  | .lam b => .lam (freeze b)
  | .app p q => pair (freeze p) (freeze q)

theorem rigid (t : T) : Normal (freeze t) := by
  induction t with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | app _ _ l r =>
    exact .lam (.app (.app (.var _)) (.app (.var _) (.var _) l) r)

theorem freezeScope {n} (h : t.Scoped n) : (freeze t).Scoped n := by
  induction t generalizing n with
  | var => exact h
  | lam _ ih => exact ih h
  | app _ _ l r =>
    exact ⟨⟨Nat.zero_lt_succ n,(l h.1).mono (Nat.le_succ n)⟩,(r h.2).mono (Nat.le_succ n)⟩

theorem inject (e : freeze a = freeze b) : a = b := by
  induction a generalizing b with
  | var => cases b <;> simp_all [freeze,pair]
  | lam a ih =>
    cases b with
    | app => cases a <;> simp [freeze,pair] at e
    | var => cases e
    | lam => exact congrArg T.lam (ih (T.lam.inj e))
  | app p q l r =>
    cases b with
    | lam b => cases b <;> simp [freeze,pair] at e
    | var => cases e
    | app =>
      simp only [freeze,pair,T.lam.injEq,T.app.injEq,true_and] at e
      rw [l e.1,r e.2]

abbrev exactSet := target freeze
abbrev twins := target id

theorem closedTargets (h : exactSet t ∨ twins t) : t.Closed := by
  have both {u v : T} (x : u.Closed) (y : v.Closed) : (pair u v).Closed :=
    ⟨⟨Nat.zero_lt_succ _,x.scoped 1⟩,y.scoped 1⟩
  rcases h with x|y
  · obtain ⟨_,b,rfl⟩ := shape _ x
    exact both (freezeScope b) b
  · obtain ⟨_,b,rfl⟩ := shape _ y
    exact both b b

theorem backwards (X : T → Prop) (r : Red N M) : NamedBelow (SA X) M N := by
  apply (named_order (P := SA X) sa_head).mpr
  rintro C ⟨_,e,h⟩
  exact ⟨_,(C.red id r).trans e,h⟩

theorem exactOrder : NamedBelow (SA exactSet) M N ↔ Red N M := by
  refine ⟨fun h => ?_,backwards _⟩
  obtain ⟨n,_,r,g⟩ := test freeze h
  obtain ⟨v,_,rfl⟩ := shape _ g
  obtain ⟨_,_,e,p,q⟩ := unpair r
  cases e
  have k := inject ((rigid _).rigid p)
  subst v
  exact unpad q

theorem allOrders : NamedBelow (SA exactSet) M N ↔
    ∀ X : T → Prop, NamedBelow (SA X) M N :=
  ⟨fun h X => backwards X (exactOrder.mp h),fun h => h _⟩

theorem exactTrees :
    response (.active exactSet) M = response (.active exactSet) N ↔ Red M N ∧ Red N M := by
  rw [← Interaction.main]
  constructor
  · intro h
    exact ⟨exactOrder.mp (fun C => (h C).mpr),exactOrder.mp (fun C => (h C).mp)⟩
  · exact fun h C => ⟨exactOrder.mpr h.2 C,exactOrder.mpr h.1 C⟩

theorem allTrees : response (.active exactSet) M = response (.active exactSet) N ↔
    ∀ X : T → Prop, response (.active X) M = response (.active X) N := by
  refine ⟨fun h X => ?_,fun h => h _⟩
  obtain ⟨u,v⟩ := exactTrees.mp h
  exact (Interaction.main _ _ _).mp (fun C => ⟨backwards X v C,backwards X u C⟩)

/-- One twin may reduce alone. Rejoin the copies before testing membership. -/
theorem twinStable {p q} (r : Red p q) (s : Reaches twins p) : Reaches twins q := by
  obtain ⟨_,e,x⟩ := s
  obtain ⟨v,b,rfl⟩ := shape id x
  obtain ⟨_,d,k⟩ := r.join e
  obtain ⟨_,_,rfl,l,m⟩ := unpair k
  obtain ⟨_,g,h⟩ := l.join m
  exact ⟨_,d.trans (pairRed g h), hit id (Red.closed (m.trans h) b)⟩

def Stable (X : T → Prop) := ∀ {p q}, Red p q → (SA X p ↔ SA X q)

theorem stableTwins : Stable twins := (saturation _).mpr twinStable

theorem stableEq (s : Stable X) (e : M ≋ N) :
    response (.active X) M = response (.active X) N := by
  obtain ⟨_,p,q⟩ := e
  exact (tlca18 _ _ _).mp (fun C => (s (C.red id p)).trans (s (C.red id q)).symm)

theorem twinOrder : NamedBelow (SA twins) M N ↔ M ≋ N := by
  constructor
  · intro h
    obtain ⟨n,_,r,g⟩ := test id h
    obtain ⟨v,_,rfl⟩ := shape id g
    obtain ⟨_,_,e,p,q⟩ := unpair r
    cases e
    exact unpadJoin (n := n) ⟨_,p,q⟩
  · exact fun e C => ((Interaction.main _ _ _).mpr (stableEq stableTwins e) C).mp

theorem twinTrees : response (.active twins) M = response (.active twins) N ↔ M ≋ N :=
  ⟨fun h => twinOrder.mp (fun C => ((Interaction.main _ _ _).mpr h C).mp),
    stableEq stableTwins⟩

theorem stableTrees : response (.active twins) M = response (.active twins) N ↔
    ∀ X : T → Prop, Stable X → response (.active X) M = response (.active X) N :=
  ⟨fun h _ s => stableEq s (twinTrees.mp h),fun h => h _ stableTwins⟩

/-! Strictness controls. -/

theorem oneWay :
    response (.active twins) (ident ⬝ ident) = response (.active twins) ident ∧
    response (.active exactSet) (ident ⬝ ident) ≠ response (.active exactSet) ident :=
  ⟨twinTrees.mpr redex_parameter.1.eqv,
   fun h => redex_parameter.2 (allTrees.mp h _)⟩

theorem dropStack {l : List T} (d : Floor t l) (s : List T) :
    SA X (spine t s) → SA X t := by
  induction s generalizing t l with
  | nil => exact id
  | cons a s ih => exact fun h => d.drop (ih (.push .refl d) h)

theorem miss (norm : ∀ t, X t → Normal t) (d : Dark a) (s : List T) :
    ¬ SA X (spine (loop ⬝ a) s) := by
  intro h
  have g := dropStack (.push .refl (.root loop_root)) s h
  obtain ⟨u,r,x⟩ := channel.mp g
  exact d [] u (norm u x) r

theorem invisible (norm : ∀ t, X t → Normal t)
    (ca : a.Closed) (da : Dark a) (cb : b.Closed) (db : Dark b) :
    response (.active X) (loop ⬝ a) = response (.active X) (loop ⬝ b) := by
  apply (tlca18 _ _ _).mp
  intro C
  let F : Family := fun i => C.fill ((i 0).read ident id) id
  suffices SA X (F (constantBoard (loop ⬝ a))) ↔ SA X (F (constantBoard (loop ⬝ b))) by
    simpa only [F,constantBoard,read_quote,Mode.obs] using this
  by_cases v : ∃ q, Visit F q
  · obtain ⟨q,e⟩ := v
    exact e.compare (.active X) (loop_closed.app ca) (loop_closed.app cb)
      (fun l r => iff_of_false (miss norm da l) (miss norm db r))
  · have silent : Silent F := fun q u => v ⟨q,u⟩
    have board {t : T} (c : t.Closed) : DarkBoard (constantBoard (loop ⬝ t)) :=
      fun _ => ⟨_,loop_closed.app c,fun s => dark_loop (t :: s),rfl⟩
    have move {i : Board} := passive_forces (i := i) norm (C.symbolic id) silent
    exact ⟨fun h => move (board ca) h _,fun h => move (board cb) h _⟩

theorem gap :
    (∀ Y : T → Prop, (∀ t, Y t → Normal t) →
      response (.active Y) (loop ⬝ loop) = response (.active Y) (loop ⬝ (loop ⬝ ident))) ∧
    response (.active twins) (loop ⬝ loop) ≠ response (.active twins) (loop ⬝ (loop ⬝ ident)) := by
  constructor
  · exact fun _ norm => invisible norm loop_closed dark_loop
      (loop_closed.app (Mode.probes .weak).1) (fun l => dark_loop (ident :: l))
  · intro h
    obtain ⟨_,r,s⟩ := twinTrees.mp h
    obtain ⟨_,_,rfl,_,p⟩ := r.app_inv loop_root.noLam
    obtain ⟨_,_,e,_,q⟩ := s.app_inv loop_root.noLam
    cases e
    exact root_iff.mp ((root_red p).mp loop_root) ((top_red q).mp ⟨_,.refl,loop_root.noLam⟩)

end TLCA18.Universal
