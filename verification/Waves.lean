import FrameCodes

/-! Positive reduction evidence in one number. Both reduction length
and the time of a successful machine observation are existential. -/
namespace TLCA18.Index
open Interaction T Classification

def wave (p : T) : Nat → List T
  | 0 => [p]
  | n+1 => let l := wave p n
           l ++ l.flatMap Upper.next

theorem waveP : P (fun z : T × Nat => wave z.1 z.2) := by
  apply P.iter (u := wave) (s := fun _ _ l => l ++ l.flatMap Upper.next)
    (P.self.cons (P.const [])) _ (fun _ _ => rfl)
  numeric [P.next]

variable {α : Type} [Enc α] {p q : T}

theorem P.waveN {a : α → T} {b : α → Nat} (h : P a) (k : P b) :
    P (fun x => wave (a x) (b x)) := waveP.comp (h.mk k)

theorem wave_sound {n} (h : q ∈ wave p n) : Red p q := by
  induction n generalizing q with
  | zero => simp [wave] at h; subst q; exact .refl
  | succ n ih =>
    simp only [wave,List.mem_append,List.mem_flatMap,Upper.step] at h
    rcases h with a|⟨_,b,c⟩
    · exact ih a
    · exact (ih b).trans c.parallel.red

theorem wave_complete (h : Red p q) : ∃ n, q ∈ wave p n := by
  replace h := reduction.mp h
  induction h with
  | refl => exact ⟨0,List.Mem.head _⟩
  | @step a b c d _ ih =>
    obtain ⟨k,e⟩ := ih
    have go (n) : ∀ t ∈ wave b n, t ∈ wave a (n+1) := by
      induction n with
      | zero =>
        intro t r
        simp [wave] at r
        subst t
        exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,.head _,Upper.step.mpr d⟩)
      | succ n u =>
        intro t r
        rw [wave] at r
        simp only [List.mem_append,List.mem_flatMap] at r
        rw [wave]
        rcases r with r|⟨v,i,j⟩
        · exact List.mem_append_left _ (u _ r)
        · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨v,u _ i,j⟩)
    exact ⟨k+1,go k _ e⟩

def meetAt (p q : T) (n : Nat) :=
  (wave p (L n)).any fun t => decide (t ∈ wave q (R n))

theorem meet_iff : (∃ n, meetAt p q n = true) ↔ p ≋ q := by
  simp only [meetAt,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,_,h,k⟩; exact ⟨_,wave_sound h,wave_sound k⟩
  · rintro ⟨u,d,g⟩
    obtain ⟨i,r⟩ := wave_complete d
    obtain ⟨j,s⟩ := wave_complete g
    exact ⟨pair i j,u,by simpa,by simpa⟩

abbrev Stage := Nat → T → Nat → Bool
def Staged (f : Stage) := P (fun z : Nat × T × Nat => f z.1 z.2.1 z.2.2)
def Lang (f : Stage) (e : Nat) (p : T) := ∃ i, f e p i = true
def hit (f : Stage) (e : Nat) (p : T) (n : Nat) :=
  (wave p (L n)).any fun q => f e q (R n)

variable {f : Stage} {e : Nat}

theorem hit_iff : (∃ n, hit f e p n = true) ↔ Reaches (Lang f e) p := by
  simp only [hit,List.any_eq_true]
  constructor
  · rintro ⟨_,_,h,k⟩; exact ⟨_,wave_sound h,_,k⟩
  · rintro ⟨q,d,j,k⟩
    obtain ⟨i,h⟩ := wave_complete d
    exact ⟨pair i j,q,by simpa,by simpa⟩

theorem Staged.useAt (h : Staged f) {u n : α → Nat} {a : α → T}
    (b : P u) (c : P a) (d : P n) : P (fun x => f (u x) (a x) (n x)) :=
  P.comp h (b.mk (c.mk d))

theorem Staged.hitAt (h : Staged f) {u n : α → Nat} {a : α → T}
    (b : P u) (c : P a) (d : P n) : P (fun x => hit f (u x) (a x) (n x)) :=
  (c.waveN d.leftN).any (f := fun x t => f (u x) t (R (n x)))
    (h.useAt (b.comp P.self.fst) P.self.snd (d.rightN.comp P.self.fst))

def back (f : Stage) (e d w : Nat) : Bool :=
  let z : T × T × Nat × Nat := read d
  !(f e z.1 z.2.2.1 && decide (z.2.1 ∈ wave z.1 z.2.2.2)) || hit f e z.2.1 w

theorem back_iff : (∀ d, ∃ w, back f e d w = true) ↔ Returns (Lang f e) := by
  constructor
  · intro h p q a b
    obtain ⟨k,r⟩ := a
    obtain ⟨j,g⟩ := wave_complete b
    obtain ⟨w,u⟩ := h (code (p,q,k,j))
    exact hit_iff.mp ⟨w,by simpa only [back,recover,r,g,decide_true,Bool.and_self,
      Bool.not_true,Bool.false_or] using u⟩
  · intro h d
    unfold back
    generalize (read d : T × T × Nat × Nat) = z
    obtain ⟨p,q,i,j⟩ := z
    by_cases a : f e p i = true ∧ q ∈ wave p j
    · obtain ⟨w,k⟩ := hit_iff.mpr (h ⟨i,a.1⟩ (wave_sound a.2))
      exact ⟨w,by simp [k]⟩
    · refine ⟨0,?_⟩
      have b : (f e p i && decide (q ∈ wave p j)) = false := by
        rw [Bool.eq_false_iff]; simpa using a
      simp [b]

theorem backP (h : Staged f) : P (fun z : Nat × Nat × Nat => back f z.1 z.2.1 z.2.2) := by
  let test := fun (e : Nat) (z : T × T × Nat × Nat) (w : Nat) =>
    !(f e z.1 z.2.2.1 && decide (z.2.1 ∈ wave z.1 z.2.2.2)) || hit f e z.2.1 w
  have a : P (fun p : Nat × (T × T × Nat × Nat) × Nat => test p.1 p.2.1 p.2.2) := by
    unfold test
    exact ((h.useAt P.self.fst P.self.snd.fst.fst P.self.snd.fst.snd.snd.fst).conj
      (P.self.snd.fst.snd.fst.mem (P.self.snd.fst.fst.waveN P.self.snd.fst.snd.snd.snd))).neg.disj
      (h.hitAt P.self.fst P.self.snd.fst.snd.fst P.self.snd.snd)
  exact a.comp (P.self.fst.mk (P.self.snd.fst.decode.mk P.self.snd.snd))

end TLCA18.Index
