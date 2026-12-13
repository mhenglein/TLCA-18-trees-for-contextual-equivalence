import Course

/-! List operations preserve numerical primitive recursiveness. -/
namespace TLCA18.Index
variable {α β γ : Type} [Enc α] [Enc β] [Enc γ]

def listNum : List α → Nat
  | [] => 0
  | x::l => pair (code x) (listNum l) + 1

instance : Enc (List α) where
  code := listNum
  inj := by
    intro a b
    induction a generalizing b with
    | nil => cases b <;> simp [listNum]
    | cons x l ih =>
      cases b with
      | nil => simp [listNum]
      | cons y m =>
        simp only [listNum,Nat.succ.injEq]
        intro e
        have a : x = y := Enc.inj (by simpa using congrArg L e)
        have b : l = m := ih (by simpa using congrArg R e)
        rw [a,b]

@[simp] theorem nilCode : code ([] : List α) = 0 := rfl
@[simp] theorem consCode (a : α) (l : List α) :
    code (a::l) = pair (code a) (code l) + 1 := rfl

theorem child (n : Nat) : R n < n+1 :=
  Nat.lt_succ_of_le (by simpa using (components (L n) (R n)).2)

def unpackList [Full α] : (n : Nat) → List α
  | 0 => []
  | n+1 => read (L n) :: unpackList (R n)
termination_by n => n
decreasing_by exact child n

theorem numList [Full α] (n) : code (unpackList n : List α) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero => rw [unpackList,nilCode]
    | succ n => rw [unpackList,consCode,fill,ih _ (child n),join]

instance [Full α] : Full (List α) := ⟨unpackList,numList⟩

namespace P
variable [Full β] [Full γ] {l : α → List β} {y : α → β}

omit [Full β] in
theorem cons (h : P y) (k : P l) : P (fun x => y x :: l x) := by
  obtain ⟨_,a,u⟩ := h
  obtain ⟨_,b,v⟩ := k
  exact ⟨_,(a.mk b).inc,fun x => by rw [u,v]; rfl⟩

theorem foldList {z : α → γ} {f : α → β → γ → γ}
    (a : P l) (b : P z) (c : P (fun p : α × β × γ => f p.1 p.2.1 p.2.2)) :
    P (fun x => (l x).foldr (f x) (z x)) := by
  let step := fun (x : α) (t : List β) (db : Nat) =>
    if decide (code t = 0) then z x else
    f x (read (L (code t - 1))) (prev t db (read (R (code t - 1))))
  have h : P (fun p : α × List β => p.2.foldr (f p.1) (z p.1)) := by
    apply course (fun x t => t.foldr (f x) (z x)) step
    · have i : P (fun p : α × List β × Nat => code p.2.1 - 1) :=
        self.snd.fst.encode.minus (const 1)
      exact (self.snd.fst.encode.test (const 0)).select (b.comp self.fst)
        (c.comp (self.fst.mk (i.leftN.decode.mk
          (self.snd.fst.prevN self.snd.snd i.rightN.decode))))
    · intro x t db ih
      cases t with
      | nil => rfl
      | cons v r =>
        have small : code r < code (v::r) := Nat.lt_succ_of_le (components _ _).2
        simp [step,ih r small]
  exact h.comp (self.mk a)

theorem append {r : α → List β} (a : P l) (b : P r) :
    P (fun x => l x ++ r x) := by
  have e (m k : List β) : m.foldr List.cons k = m ++ k := by induction m <;> simp_all
  simpa only [e] using
    foldList (f := fun _ => List.cons) a b (self.snd.fst.cons self.snd.snd)

theorem map {f : α → β → γ} (a : P l) (b : P (fun p : α × β => f p.1 p.2)) :
    P (fun x => (l x).map (f x)) := by
  have e (x : α) (k : List β) : k.map (f x) =
      k.foldr (fun v r => f x v :: r) [] := by induction k <;> simp_all
  simp only [e]
  exact foldList (f := fun x v r => f x v :: r) a (const [])
    ((b.comp (self.fst.mk self.snd.fst)).cons self.snd.snd)

theorem flatMap {f : α → β → List γ} (a : P l) (b : P (fun p : α × β => f p.1 p.2)) :
    P (fun x => (l x).flatMap (f x)) := by
  have e (x : α) (k : List β) : k.flatMap (f x) =
      k.foldr (fun v r => f x v ++ r) [] := by induction k <;> simp_all
  simp only [e]
  exact foldList (f := fun x v r => f x v ++ r) a (const [])
    ((b.comp (self.fst.mk self.snd.fst)).append self.snd.snd)

theorem filter {f : α → β → Bool} (a : P l) (b : P (fun p : α × β => f p.1 p.2)) :
    P (fun x => (l x).filter (f x)) := by
  have e (x : α) (k : List β) : k.filter (f x) =
      k.foldr (fun v r => if f x v then v :: r else r) [] := by
    induction k with
    | nil => rfl
    | cons v k ih => cases e : f x v <;> simp [e,ih]
  simp only [e]
  exact foldList (f := fun x v r => if f x v then v :: r else r) a (const [])
    ((b.comp (self.fst.mk self.snd.fst)).select (self.snd.fst.cons self.snd.snd) self.snd.snd)

theorem any {f : α → β → Bool} (a : P l) (b : P (fun p : α × β => f p.1 p.2)) :
    P (fun x => (l x).any (f x)) := by
  have e (x : α) (k : List β) : k.any (f x) =
      !(decide (code (k.filter (f x)) = 0)) := by
    induction k with
    | nil => rfl
    | cons v k ih => cases u : f x v <;> simp [u,ih]
  simp only [e]
  exact (((a.filter (f := f) b).encode.test (const 0))).neg

theorem all {f : α → β → Bool} (a : P l) (b : P (fun p : α × β => f p.1 p.2)) :
    P (fun x => (l x).all (f x)) := by
  have e (x : α) (k : List β) : k.all (f x) = !(k.any fun v => !(f x v)) := by
    induction k with
    | nil => rfl
    | cons v k ih => cases u : f x v <;> simp [u,ih]
  simp only [e]
  exact (a.any (f := fun x v => !(f x v)) b.neg).neg

theorem mem [DecidableEq β] (a : P y) (b : P l) : P (fun x => decide (y x ∈ l x)) := by
  have e (x : α) : decide (y x ∈ l x) = (l x).any (fun v => decide (y x = v)) := by
    apply Bool.eq_iff_iff.mpr; simp [List.any_eq_true]
  simp only [e]
  exact b.any (f := fun x v => decide (y x = v)) ((a.comp self.fst).test self.snd)

theorem range {n : α → Nat} (h : P n) : P (fun x => List.range (n x)) :=
  (iter (u := fun _ : α => List.range) (s := fun _ i l => l ++ [i])
    (P.const []) (self.snd.snd.append (self.snd.fst.cons (const [])))
    (fun _ _ => List.range_succ)).comp (self.mk h)

end P
end TLCA18.Index
