import DivergentEquality

/-! Weak head runs, finite substitutions and certificates for floors. -/
namespace TLCA18.Divergent
open Interaction T Index Oracle Ber
variable {p q : T} {l : List T}

def turn : T → T
  | .var i => .var i
  | .lam b => .lam b
  | .app f a => splitT f (fun _ => turn f ⬝ a) (fun b => b.inst a)
      (fun _ _ => turn f ⬝ a)

theorem turnP : P turn := by
  apply P.simple _ T.var (fun p _ => lam p)
    (fun f a r _ => splitT f (fun _ => r ⬝ a) (fun b => b.inst a) (fun _ _ => r ⬝ a))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  · numeric []
  · numeric []
  · apply P.casesT P.self.fst
    · numeric []
    · exact P.self.snd.inst P.self.fst.snd.fst
    · numeric []

theorem turnRun (p : T) : Hs p (turn p) := by
  induction p with
  | var | lam => exact .refl
  | app f a ih _ =>
    cases f with
    | var | app => exact ih.left a
    | lam => exact H.root.hs

theorem turnStep (h : H p q) : turn p = q := by
  induction h with
  | root => rfl
  | @left p u v e ih =>
    cases p with
    | var | lam => cases e
    | app => exact congrArg (· ⬝ _) ih

def run (p : T) : Nat → T
  | 0 => p
  | n+1 => turn (run p n)

theorem runP : P (fun z : T × Nat => run z.1 z.2) :=
  P.iter (u := run) (s := fun _ _ => turn) P.self (turnP.comp P.self.snd.snd)
    (fun _ _ => rfl)

theorem runIff : Hs p q ↔ ∃ n, run p n = q := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | @step a b _ d r ih =>
      obtain ⟨n,rfl⟩ := ih
      refine ⟨n+1,?_⟩
      clear r
      induction n with
      | zero => exact turnStep d
      | succ i ih => exact congrArg turn ih
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact .refl
    | succ _ ih => exact ih.trans (turnRun _)

def neutral : T → Nat
  | .var _ => 1
  | .lam _ => 0
  | .app p _ => neutral p

theorem neutralP : P neutral := by
  apply P.simple neutral (fun _ => 1) (fun _ _ => 0) (fun _ _ a _ => a)
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  all_goals numeric []

theorem neutralIff : neutral p = 1 ↔ Neutral p := by
  constructor
  · induction p with
    | var => exact fun _ => .var _
    | lam => exact fun h => nomatch h
    | app _ _ ih _ => exact fun h => .app (ih h)
  · intro h
    induction h with
    | var => rfl
    | app _ ih => exact ih

def rebuild (p : T) (l : List T) := l.foldr (fun a f => f ⬝ a) p

theorem rebuildP : P (fun z : T × List T => rebuild z.1 z.2) :=
  P.foldList (f := fun _ a f => f ⬝ a) P.self.snd P.self.fst
    (P.self.snd.snd.app P.self.snd.fst)

theorem floorIff : Floor p l ↔ ∃ u, Root u ∧ Hs p (rebuild u l) := by
  constructor
  · intro f
    induction f with
    | root h => exact ⟨_,h,.refl⟩
    | push e _ ih =>
      obtain ⟨u,h,d⟩ := ih
      exact ⟨u,h,e.trans (d.left _)⟩
  · rintro ⟨u,h,d⟩
    apply Floor.prepend _ d
    clear d
    induction l with
    | nil => exact .root h
    | cons _ _ ih => exact .push .refl ih

def substAt (w : List Nat) (d i : Nat) :=
  if decide (i+1-d = 0) then T.var i else (read (lookup w (i-d)) : T).ren (fun j => j+d)

def subst (w : List Nat) (i : Nat) := (read (lookup w i) : T)

theorem substUp (w d) : up (substAt w d) = substAt w (d+1) := by
  funext i
  cases i with
  | zero => simp [up,ext,substAt]
  | succ i =>
    simp [up,ext,substAt]
    split
    · rfl
    · rw [ren_ren]; rfl

theorem substP : P (fun z : List Nat × T => z.2.sub (subst z.1)) := by
  have g : P (fun z : List Nat × T × Nat => z.2.1.sub (substAt z.1 z.2.2)) := by
    apply P.tree (fun w t d => t.sub (substAt w d)) substAt (fun _ _ _ b => .lam b)
      (fun _ _ _ _ p q => p ⬝ q)
    · intros; rfl
    · intros; rw [sub_lam,substUp]
    · intros; rfl
    · unfold substAt
      apply P.select _ P.self.snd.snd.var
      · exact (lookupP P.self.fst (P.self.snd.snd.minus P.self.snd.fst)).decode.shift P.self.snd.fst
      · numeric []
    · numeric []
    · numeric []
  have eq (w) : substAt w 0 = subst w := by
    funext i
    simp [substAt,subst]
    exact ren_id _
  simpa only [eq] using g.comp (P.self.fst.mk (P.self.snd.mk (P.const 0)))

theorem finiteSub (s : Nat → T) (l : List T) :
    ∃ w, ∀ p ∈ l, p.sub (subst w) = p.sub s := by
  obtain ⟨k,d⟩ : ∃ k, ∀ p ∈ l, width p ≤ k := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons u l ih =>
      obtain ⟨k,v⟩ := ih
      refine ⟨max (width u) k,?_⟩
      simp only [List.forall_mem_cons]
      exact ⟨Nat.le_max_left _ _,fun p a => Nat.le_trans (v p a) (Nat.le_max_right _ _)⟩
  refine ⟨(List.range k).map (fun i => code (s i)),fun p h => ?_⟩
  apply (scope_width (d p h)).sub_congr
  intro i b
  simp [subst,lookup,List.getElem?_range b]

end TLCA18.Divergent
