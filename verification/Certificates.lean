import Schemes

/-! A certificate lists proposed evaluations with two intermediate
values. Check from right to left, keeping only justified entries. -/
namespace TLCA18.Index.Scheme

abbrev DB := List (Nat × Nat × Nat)
abbrev Entry := Nat × Nat × Nat × Nat × Nat
abbrev Proof := List Entry

def rule (d : DB) (e x y a b : Nat) : Bool :=
  let p := L (R e)
  let q := R (R e)
  if decide (L e = 0) then decide (y = basic (R e) x) else
  if decide (L e = 1) then
    decide ((p,x,a) ∈ d) && decide ((q,x,b) ∈ d) && decide (y = pair a b) else
  if decide (L e = 2) then
    decide ((q,x,a) ∈ d) && decide ((p,a,y) ∈ d) else
  if decide (R x = 0) then decide ((p,L x,y) ∈ d) else
    decide ((e,pair (L x) (R x-1),a) ∈ d) &&
    decide ((q,pair (L x) (pair (R x-1) a),y) ∈ d)

def verify (l : Proof) : DB :=
  l.foldr (fun z d =>
    if rule d z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 then
      (z.1,z.2.1,z.2.2.1) :: d else d) []

variable {α : Type} [Enc α]

theorem basicP {a b : α → Nat} (u : P a) (v : P b) : P (fun x => basic (a x) (b x)) := by
  have br {k : Nat} {f g : α → Nat} (h : P f) (j : P g) :
      P (fun x => if a x = k then f x else g x) := by
    simpa only [decide_eq_true_eq] using (u.test (P.const k)).select h j
  unfold basic
  exact br v (br (v.plus (P.const 1)) (br v.leftN (br v.rightN (u.minus (P.const 4)))))

theorem ruleP :
    P (fun z : DB × Entry => rule z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  simp only [rule]
  numeric [basicP]

theorem verifyP : P verify := by
  unfold verify
  apply P.foldList (f := fun _ (z : Entry) (d : DB) =>
    if rule d z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 then
      (z.1,z.2.1,z.2.2.1) :: d else d) P.self (P.const [])
  apply P.select (ruleP.comp (P.self.snd.snd.mk P.self.snd.fst))
  all_goals numeric []

def Sound (d : DB) := ∀ e x y, (e,x,y) ∈ d → eval e x = y

theorem eval_rec {e : Nat} (a : L e ≠ 0) (b : L e ≠ 1) (c : L e ≠ 2) :
    eval e = recursor (eval (L (R e))) (eval (R (R e))) := by
  rw [eval]; simp only [a,b,c,op,↓reduceDIte,↓reduceIte]

theorem rule_sound {d e x y a b} (s : Sound d) (h : rule d e x y a b = true) :
    eval e x = y := by
  simp only [rule,decide_eq_true_eq] at h
  split at h
  · rename_i u; rw [eval,dite_eq_left u]; exact (of_decide_eq_true h).symm
  · rename_i u
    split at h
    · rename_i v
      simp only [Bool.and_eq_true,decide_eq_true_eq] at h
      rw [eval,dite_eq_right u,op,ite_eq_left v]
      rw [s _ _ _ h.1.1,s _ _ _ h.1.2,h.2]
    · rename_i v
      split at h
      · rename_i w
        simp only [Bool.and_eq_true,decide_eq_true_eq] at h
        rw [eval,dite_eq_right u,op,ite_eq_right v,ite_eq_left w]
        rw [s _ _ _ h.1,s _ _ _ h.2]
      · rename_i w
        have eq := eval_rec u v w
        split at h
        · rename_i z
          have l : x = pair (L x) 0 := by rw [← z,join]
          exact (congrArg (eval e) l).trans (by rw [eq,recursion_zero]; exact s _ _ _ (of_decide_eq_true h))
        · rename_i z
          simp only [Bool.and_eq_true,decide_eq_true_eq] at h
          have l : x = pair (L x) (R x-1+1) := by rw [Nat.sub_add_cancel (by omega),join]
          refine (congrArg (eval e) l).trans ?_
          rw [eq,recursion_step,← eq, s _ _ _ h.1,s _ _ _ h.2]

theorem verified (l : Proof) : Sound (verify l) := by
  induction l with
  | nil => intro _ _ _ h; cases h
  | cons z l ih =>
    obtain ⟨p,q,r,a,b⟩ := z
    intro e x y h
    change (e,x,y) ∈ (if rule (verify l) p q r a b then (p,q,r) :: verify l else verify l) at h
    split at h
    · rename_i k
      cases h with
      | head => exact rule_sound ih k
      | tail _ t => exact ih _ _ _ t
    · exact ih _ _ _ h
/-- A derivation can extend any already checked database. This lets
two subcomputations share the same finite certificate. -/
def Derives (e x : Nat) :=
  ∀ l, ∃ m, verify l ⊆ verify m ∧ (e,x,eval e x) ∈ verify m

theorem add_rule {e x : Nat} {l m : Proof} (a b : Nat) (h : verify l ⊆ verify m)
    (k : rule (verify m) e x (eval e x) a b = true) :
    ∃ t, verify l ⊆ verify t ∧ (e,x,eval e x) ∈ verify t := by
  let t := (e,x,eval e x,a,b) :: m
  have r : verify t = (e,x,eval e x) :: verify m := by
    change (if rule (verify m) e x (eval e x) a b then _ else _) = _
    rw [k]; rfl
  exact ⟨t,by rw [r]; exact fun _ i => .tail _ (h i),by rw [r]; exact .head _⟩

theorem derives (e x : Nat) : Derives e x := by
  induction e using Nat.strongRecOn generalizing x with
  | ind e ih =>
    by_cases a : L e = 0
    · intro l
      apply add_rule (m := l) 0 0 (List.Subset.refl _)
      have eq : eval e = basic (R e) := by rw [eval,dite_eq_left a]
      simp [rule,a,eq]
    let p := L (R e)
    let q := R (R e)
    have f := ih p (earlier a).1
    have g := ih q (earlier a).2
    by_cases b : L e = 1
    · intro l
      obtain ⟨m,r,u⟩ := f x l
      obtain ⟨n,s,v⟩ := g x m
      apply add_rule (eval p x) (eval q x) (r.trans s)
      have eq : eval e x = pair (eval p x) (eval q x) := by
        rw [eval,dite_eq_right a,op,ite_eq_left b]
      simp [rule,b,eq]
      exact ⟨s u,v⟩
    by_cases c : L e = 2
    · intro l
      obtain ⟨m,r,v⟩ := g x l
      obtain ⟨n,s,u⟩ := f (eval q x) m
      apply add_rule (eval q x) 0 (r.trans s)
      have eq : eval e x = eval p (eval q x) := by
        rw [eval,dite_eq_right a,op,ite_eq_right b,ite_eq_left c]
      simp [rule,c,eq]
      exact ⟨s v,u⟩
    have eq := eval_rec a b c
    rw [← join x]
    generalize L x = i
    generalize R x = j
    induction j with
    | zero =>
      intro l
      obtain ⟨m,r,u⟩ := f i l
      apply add_rule 0 0 r
      have k : eval e (pair i 0) = eval p i := by rw [eq,recursion_zero]
      simp only [rule,decide_eq_true_eq,a,b,c,↓reduceIte,left,right,k]
      exact u
    | succ j h =>
      intro l
      obtain ⟨m,r,u⟩ := h l
      obtain ⟨n,s,v⟩ := g (pair i (pair j (eval e (pair i j)))) m
      apply add_rule (eval e (pair i j)) 0 (r.trans s)
      have k : eval e (pair i (j+1)) = eval q (pair i (pair j (eval e (pair i j)))) := by
        rw [eq,recursion_step]
      simp only [rule,decide_eq_true_eq,a,b,c,↓reduceIte,left,right,Nat.succ_ne_zero,
        Nat.add_sub_cancel,Bool.and_eq_true,k]
      exact ⟨s u,v⟩
def stage (e x s : Nat) :=
  if decide ((e,x,L s) ∈ verify (read (R s))) then L s + 1 else 0

theorem stageP : P (fun z : Three => stage z.1 z.2.1 z.2.2) := by
  unfold stage
  exact ((P.self.fst.mk (P.self.snd.fst.mk P.self.snd.snd.leftN)).mem
    (verifyP.comp P.self.snd.snd.rightN.decode)).select
    (P.self.snd.snd.leftN.plus (P.const 1)) (P.const 0)

theorem answer {e x y} : Answers stage e x y ↔ eval e x = y := by
  constructor
  · rintro ⟨s,h⟩
    unfold stage at h
    split at h
    · rename_i a
      exact (verified _ _ _ _ (of_decide_eq_true a)).trans (Nat.succ.inj h)
    · contradiction
  · rintro rfl
    obtain ⟨t,_,k⟩ := derives e x []
    exact ⟨pair (eval e x) (code t),by simp [stage,k]⟩

def schemes : Numbering where
  sim := stage
  bounded := stageP
  unique p q := (answer.mp p).symm.trans (answer.mp q)
  insert h := by
    obtain ⟨e,rfl⟩ := expresses h
    exact ⟨fixArg e, fixPR e, fun n x => answer.mpr (fixed e n x)⟩

/-- All indices here are total primitive recursive codes. The answer
is yes precisely at output 1, so each is a membership decider. -/
def PrimitiveRecovery (e : Nat) :=
  Classification.Recovers (fun p => eval e (code p) = 1)

theorem primitive_complete : Complete₃ PrimitiveRecovery := by
  have d (e) : schemes.Accept e = (fun p => eval e (code p) = 1) :=
    funext fun _ => propext answer
  have h : schemes.RecoversAt = PrimitiveRecovery :=
    funext fun e => congrArg Classification.Recovers (d e)
  rw [← h]
  exact schemes.enumerable_complete

end TLCA18.Index.Scheme
