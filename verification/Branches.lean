import Sites

/-! A leaf reproduces. Its right payload supplies both new leaves.
    Its left payload is discarded into an ignored field of the branch. -/
namespace TLCA18.Branches
open Interaction T Universal Classification Sites

def fork (l r y : T) := lam (.var 0 ⬝ l ⬝ r ⬝ y)
def xx := .var 1 ⬝ .var 1
def D (z : T) := lam (fork xx xx z)
def cell (y z : T) := D y ⬝ D z

variable {p q u v z y l r t : T} {X : T → Prop} {n m : Nat}

theorem forkRed (h : Red l p) (g : Red r q) (a : Red y z) :
    Red (fork l r y) (fork p q z) :=
  (((h.right (.var 0)).app g).app a).lam

theorem payloadRed (h : Red z t) : Red (cell y z) (cell y t) :=
  (forkRed .refl .refl h).lam.right _

theorem closedD (c : z.Closed) : (D z).Closed :=
  by simp [D,fork,xx,Closed,Scoped,c.scoped 2]

theorem unfoldCell (c : z.Closed) :
    ∃ w, (fork xx xx y).inst (D z) = fork (cell z z) (cell z z) w := by
  refine ⟨y.sub (up (ext (D z) T.var)),?_⟩
  simp [inst,fork,xx,cell,up,ext,sub,(closedD c).ren]

theorem forkStep (g : Par (fork l r y) t) :
    ∃ a b w, t = fork a b w ∧ Par l a ∧ Par r b ∧ Par y w := by
  cases g with
  | lam h => cases h with
    | app x y => cases x with
      | app f b => cases f with
        | app e a => cases e; exact ⟨_,_,_,rfl,a,b,y⟩

theorem sameXX (g : Par xx t) : t = xx := by
  cases g with
  | app a b => cases a; cases b; rfl

theorem bodyStep (g : Par (fork xx xx y) t) : ∃ w, t = fork xx xx w ∧ Par y w := by
  obtain ⟨_,_,w,rfl,a,b,h⟩ := forkStep g
  rw [sameXX a,sameXX b]
  exact ⟨_,rfl,h⟩

theorem stepD (g : Par (D y) t) : ∃ w, t = D w ∧ Par y w := by
  cases g with
  | lam h =>
    obtain ⟨w,rfl,a⟩ := bodyStep h
    exact ⟨w,rfl,a⟩

theorem stepCell (c : z.Closed) (g : Par (cell y z) t) :
    ∃ u, Red z u ∧ ∃ w, t = cell w u ∨ t = fork (cell u u) (cell u u) w := by
  cases g with
  | app a b =>
    obtain ⟨_,rfl,_⟩ := stepD a
    obtain ⟨_,rfl,h⟩ := stepD b
    exact ⟨_,h.red,_,.inl rfl⟩
  | beta a b =>
    obtain ⟨_,rfl,_⟩ := bodyStep a
    obtain ⟨_,rfl,h⟩ := stepD b
    obtain ⟨_,e⟩ := unfoldCell (h.red.closed c) (y := _)
    exact ⟨_,h.red,_,.inr e⟩

/-- Select n distinct good leaves. Unselected subtrees are unrestricted. -/
inductive Has (X : T → Prop) : Nat → T → Prop
  | skip (p : T) : Has X 0 p
  | leaf {y z : T} : z.Closed → X z → Has X 1 (cell y z)
  | node {n m : Nat} {l r y : T} : Has X n l → Has X m r → Has X (n+m) (fork l r y)

inductive Dry (X : T → Prop) : T → Prop
  | leaf {y z : T} : z.Closed → ¬ Reaches X z → Dry X (cell y z)
  | node {l r y : T} : Dry X l → Dry X r → Dry X (fork l r y)

theorem Has.step (s : ∀ {p q}, X p → Red p q → X q)
    (a : Has X n p) (h : Par p q) : Has X n q := by
  induction a generalizing q with
  | skip => exact .skip _
  | leaf c g =>
    obtain ⟨_,b,_,rfl|rfl⟩ := stepCell c h
    · exact .leaf (b.closed c) (s g b)
    · exact .node (.leaf (b.closed c) (s g b)) (.skip _)
  | node _ _ l r =>
    obtain ⟨_,_,_,rfl,x,y,_⟩ := forkStep h
    exact .node (l x) (r y)

theorem Has.red (s : ∀ {p q}, X p → Red p q → X q)
    (a : Has X n p) (h : Red p q) : Has X n q := by
  induction h with
  | refl => exact a
  | step f _ ih => exact ih (a.step s f)

theorem Has.reachable (a : Has X n p) : Has (Reaches X) n p := by
  induction a with
  | skip => exact .skip _
  | leaf c g => exact .leaf c ⟨_,.refl,g⟩
  | node _ _ l r => exact .node l r

theorem Dry.step (a : Dry X p) (h : Par p q) : Dry X q := by
  induction a generalizing q with
  | leaf c g =>
    obtain ⟨_,b,_,rfl|rfl⟩ := stepCell c h
    · exact .leaf (b.closed c) (fun ⟨_,r,k⟩ => g ⟨_,b.trans r,k⟩)
    · have leaf : ∀ {w}, Dry X (cell w _) :=
        .leaf (b.closed c) (fun ⟨_,r,k⟩ => g ⟨_,b.trans r,k⟩)
      exact .node leaf leaf
  | node _ _ l r =>
    obtain ⟨_,_,_,rfl,x,y,_⟩ := forkStep h
    exact .node (l x) (r y)

theorem Dry.red (a : Dry X p) (h : Red p q) : Dry X q := by
  induction h with
  | refl => exact a
  | step f _ ih => exact ih (a.step f)

theorem Dry.empty (a : Dry X p) (h : Has X n p) : n = 0 := by
  induction h with
  | skip => rfl
  | leaf _ g => cases a with | leaf _ k => exact (k ⟨_,.refl,g⟩).elim
  | node _ _ l r =>
    cases a with
    | node x y => rw [l x,r y]

theorem multiply (c : z.Closed) (x : X z) (y : T) (n : Nat) :
    Reaches (Has X n) (cell y z) := by
  induction n generalizing y with
  | zero => exact ⟨_,.refl,.skip _⟩
  | succ n ih =>
    obtain ⟨w,k⟩ := unfoldCell c (y := y)
    have h : Red (cell y z) (fork (cell z z) (cell z z) w) := by
      rw [← k]
      exact (Beta.root).parallel.red
    obtain ⟨_,r,a⟩ := ih z
    exact ⟨_,h.trans (forkRed r .refl .refl),.node a (.leaf c x)⟩

theorem restore (a : Has (Reaches X) n p) (pos : 0 < n) (m : Nat) :
    Reaches (Has X m) p := by
  induction a with
  | skip => contradiction
  | @leaf y z c g =>
    obtain ⟨_,r,x⟩ := g
    obtain ⟨_,s,k⟩ := multiply (r.closed c) x y m
    exact ⟨_,(payloadRed r).trans s,k⟩
  | @node i j _ _ _ _ _ l r =>
    by_cases h : 0 < i
    · obtain ⟨_,s,a⟩ := l h
      exact ⟨_,forkRed s .refl .refl,.node a (.skip _)⟩
    · obtain ⟨_,s,a⟩ := r (by omega)
      exact ⟨_,forkRed .refl s .refl,by simpa using Has.node (X := X) (.skip _) a⟩

theorem returns (s : Returns X) (pos : 0 < n) : Returns (Has X n) := by
  intro p q a h
  exact restore (a.reachable.red (fun g r => s.forward r g) h) pos n

variable {A B : T} {k : Nat}

theorem notAt {t : T} (d : Red (loop ⬝ A) t) : ∃ z, t = loop ⬝ z := by
  obtain ⟨x,z,rfl,g,_⟩ := d.app_inv loop_root.noLam
  have fixed {p q} (h : Red p q) (e : p = loop) : q = loop := by
    induction h with
    | refl => exact e
    | step r _ ih => subst_vars; exact ih (Finite.fixedLoop r)
  exact ⟨z,by rw [fixed g rfl]⟩

theorem splitApp (e : Cuts (loop ⬝ A) B k (p ⬝ q) t) (ne : p ≠ loop) :
    ∃ a b i j, t = a ⬝ b ∧ k = i+j ∧ Cuts (loop ⬝ A) B i p a ∧ Cuts (loop ⬝ A) B j q b := by
  cases e with
  | keep => exact ⟨_,_,0,0,rfl,rfl,.keep _,.keep _⟩
  | app l r => exact ⟨_,_,_,_,rfl,rfl,l,r⟩
  | cut d => obtain ⟨_,h⟩ := notAt d; exact (ne (T.app.inj h).1).elim

theorem splitLam (e : Cuts (loop ⬝ A) B k (.lam p) t) :
    ∃ a, t = .lam a ∧ Cuts (loop ⬝ A) B k p a := by
  cases e with
  | keep => exact ⟨_,rfl,.keep _⟩
  | lam h => exact ⟨_,rfl,h⟩
  | cut d => obtain ⟨_,h⟩ := notAt d; cases h

theorem splitFork (e : Cuts (loop ⬝ A) B k (fork l r y) t) :
    ∃ a b w i j, t = fork a b w ∧ i+j ≤ k ∧
      Cuts (loop ⬝ A) B i l a ∧ Cuts (loop ⬝ A) B j r b := by
  obtain ⟨_,rfl,g⟩ := splitLam e
  obtain ⟨_,_,_,_,rfl,rfl,h,_⟩ := splitApp g (by intro z; cases z)
  obtain ⟨_,_,_,_,rfl,rfl,h,v⟩ := splitApp h (by intro z; cases z)
  obtain ⟨_,_,_,_,rfl,rfl,h,u⟩ := splitApp h (by intro z; cases z)
  cases h with
  | keep => exact ⟨_,_,_,_,_,rfl,by omega,u,v⟩
  | cut d => obtain ⟨_,h⟩ := notAt d; cases h

theorem survive (a : Has X n p) (e : Cuts (loop ⬝ A) B k p t) (lt : k < n) :
    Has (Reaches X) 1 t := by
  induction a generalizing k t with
  | skip => contradiction
  | leaf c g =>
    have zero : k = 0 := by omega
    subst k
    rw [Sites.pure e]
    exact .leaf c ⟨_,.refl,g⟩
  | @node n m _ _ _ _ _ l r =>
    obtain ⟨_,_,_,i,j,rfl,b,u,v⟩ := splitFork e
    by_cases h : i < n
    · exact .node (l u h) (.skip _)
    · exact .node (.skip _) (r v (by omega))

theorem cannot (le : k < n) : ¬ Escape (Has X n) k (loop ⬝ A) B := by
  rintro ⟨_,_,_,x,e,l,miss⟩
  exact miss (restore (survive x e (Nat.lt_of_le_of_lt l le)) (Nat.zero_lt_succ _) n)

/-- k+1 independent leaves. -/
def row (z : T) : Nat → T
  | 0 => cell ident z
  | k+1 => fork (row z k) (cell ident z) ident

theorem ready (c : z.Closed) (x : X z) (k : Nat) : Has X (k+1) (row z k) := by
  induction k with
  | zero => exact .leaf c x
  | succ k ih => exact .node ih (.leaf c x)

theorem spent (c : z.Closed) (x : ¬ Reaches X z) (k : Nat) : Dry X (row z k) := by
  induction k with
  | zero => exact .leaf c x
  | succ k ih => exact .node ih (.leaf c x)

theorem change (e : Cuts A B 1 z t) (k : Nat) : Cuts A B (k+1) (row z k) (row t k) := by
  have a : Cuts A B 1 (cell ident z) (cell ident t) :=
    .app (.keep _) (.lam (.lam (.app (.keep _) e)))
  induction k with
  | zero => exact a
  | succ k ih =>
    have g : Cuts A B (0+(k+1)+1+0) (row z (k+1)) (row t (k+1)) :=
      .lam (.app (.app (.app (.keep _) ih) a) (.keep _))
    simpa using g

theorem emptyRow (c : z.Closed) (x : ¬ Reaches X z) (k : Nat) :
    ¬ Reaches (Has X (k+1)) (row z k) := by
  rintro ⟨_,h,g⟩
  exact Nat.succ_ne_zero _ (((spent c x k).red h).empty g)

theorem both (k : Nat) : Enough (Has twins (k+1)) (k+1) := by
  intro A B a b ne
  have e : Cuts A B 1 (pair A A) (pair A B) := .lam (.app (.keep _) (.cut .refl))
  have miss : ¬ Reaches twins (pair A B) := by
    rintro ⟨_,g,h⟩
    obtain ⟨_,_,rfl⟩ := shape id h
    obtain ⟨_,_,eq,r,t⟩ := unpair g
    cases eq
    exact ne ⟨_,r,t⟩
  exact .inl ⟨_,_,_,ready (pairClosed a a) (hit id a) k,change e k,Nat.le_refl _,
    emptyRow (pairClosed a b) miss k⟩

theorem strict (k : Nat) :
    Recovers (Has twins (k+1)) ∧ Enough (Has twins (k+1)) (k+1) ∧
    ¬ Enough (Has twins (k+1)) k := by
  refine ⟨(classify _).mpr ⟨returns twinCriteria.1 (Nat.zero_lt_succ _),
    sufficient (both k)⟩,both k,?_⟩
  intro h
  have a := (Mode.probes .weak).1
  have b : first.Closed := by change 1 < 2; decide
  exact (h (loop_closed.app a) (loop_closed.app b) (identityFirst ∘ unloop)).elim
    (cannot (Nat.lt_succ_self k)) (cannot (Nat.lt_succ_self k))

end TLCA18.Branches
