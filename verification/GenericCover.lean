import GenericDecision

/-! A relative generic cannot add a decision for a new difference of
two relatively enumerable sets. First prove a disjoint cover property. -/
namespace TLCA18.Generic
open Index Oracle Divergent

abbrev joined (B : Pred) := plus B (branch B)

def tape (l w : Word) (k : Nat) :=
  (List.range k).map fun i =>
    if decide (L i = 0) then lookup l (R i) else code (decide (lookup w (R i) = 1))

theorem tapeP {α : Type} [Enc α] {l w : α → Word} {k : α → Nat}
    (a : P l) (b : P w) (c : P k) : P (fun z => tape (l z) (w z) (k z)) := by
  unfold tape
  apply P.map c.range
  exact (P.self.snd.leftN.test (P.const 0)).select
    (lookupP (a.comp P.self.fst) P.self.snd.rightN)
    ((lookupP (b.comp P.self.fst) P.self.snd.rightN).test (P.const 1)).encode

def Says (B : Pred) (f : Test Nat) (x : Nat) (w : Word) :=
  ∃ k, k ≤ w.length ∧ f (x,tape (prefixOf B k) w k) = true

variable {B A D : Pred} {f : Test Nat} {s x : Nat} {w : Word}

theorem saysCost (B : Pred) (p : P f) : Semi B (fun z : Nat × Word => Says B f z.1 z.2) := by
  let g := fun z : (Nat × Word) × Word =>
    decide (z.2.length - z.1.2.length = 0) && f (z.1.1,tape z.2 z.1.2 z.2.length)
  have a : P g := ((lengthP P.self.snd).minus
    (lengthP P.self.fst.snd) |>.test (P.const 0)).conj
    (p.comp (P.self.fst.fst.mk (tapeP P.self.snd P.self.fst.snd (lengthP P.self.snd))))
  exact finiteTest a (fun x => by simp [g,Says,Nat.sub_eq_zero_iff_le])

theorem tapeCorrect (B : Pred) {k : Nat} (d : k ≤ w.length) (e : ∃ v, word B s = w ++ v) :
    tape (prefixOf B k) w k = prefixOf (joined B) k := by
  obtain ⟨v,t⟩ := e
  apply List.map_congr_left
  intro i r
  have h := Nat.lt_of_le_of_lt (History.snd_le i) (List.mem_range.mp r)
  have b := Nat.lt_of_lt_of_le h d
  have m : R i < (word B s).length := by rw [t,List.length_append]; omega
  by_cases u : L i = 0
  · simp [joined,plus,u,lookup_prefix h]
  · have j : branch B (R i) ↔ lookup w (R i) = 1 := by
      rw [fixed B m,t,lookup,List.getElem?_append_left b]
      rfl
    have y : decide (lookup w (R i) = 1) = Degree.bit (branch B (R i)) := by
      apply Bool.eq_iff_iff.mpr
      simp [j,Degree.bit_true]
    simp [joined,plus,u,y]

theorem certified {A : Pred} (sound : ∀ x k, f (x,prefixOf (joined B) k) = true → A x)
    (v : Says B f x w) (e : ∃ u, word B s = w ++ u) : A x := by
  obtain ⟨k,d,g⟩ := v
  rw [tapeCorrect B d e] at g
  exact sound x k g

theorem possible (B : Pred) (s : Nat) (p : P f) :
    Semi B (fun x => ∃ v, Says B f x (word B s ++ v)) :=
  someCode (r := fun x v => Says B f x (word B s ++ v))
    ((saysCost B p).comp (P.self.fst.mk ((P.const (word B s)).append P.self.snd)))

theorem cover (d : CE B D) (a : CE (joined B) A) (disjoint : ∀ n, A n → ¬ D n) :
    ∃ V, CE B V ∧ (∀ n, A n → V n) ∧ ∀ n, V n → ¬ D n := by
  obtain ⟨f,p,h,c⟩ := ce_iff.mp a
  have bad : Semi B (fun w => ∃ x, D x ∧ Says B f x w) :=
    project (q := fun w x => D x ∧ Says B f x w)
      (((ce_iff.mp d).comp P.self.snd).and ((saysCost B p).comp (P.self.snd.mk P.self.fst)))
  have missing (s w) (r : ∃ x, D x ∧ Says B f x w) : ¬ ∃ v, word B s = w ++ v := by
    obtain ⟨x,y,z⟩ := r
    exact fun e => disjoint x (certified h z e) y
  obtain ⟨s,k⟩ := avoid bad missing
  refine ⟨_,ce_iff.mpr (possible B s p),?_,?_⟩
  · intro n u
    obtain ⟨j,t⟩ := c n u
    obtain ⟨v,y⟩ := extendsWord B (Nat.le_max_left s j)
    have z := Nat.le_trans (Nat.le_max_right s j) (grows B (max s j))
    rw [y] at z
    refine ⟨v,j,z,?_⟩
    rw [tapeCorrect B (s := max s j) z ⟨[],by simp [y]⟩]
    exact t j (Nat.le_refl _)
  · rintro n ⟨v,r⟩ g
    exact k v ⟨n,g,r⟩

theorem noNew (d : Difference B D) (a : Reduces D (joined B)) : Reduces D B := by
  obtain ⟨R,T,r,t,h⟩ := d
  obtain ⟨U,u,x,y⟩ := cover t a.1 (fun n e => ((h n).mp e).2)
  have g : CE B D := by
    apply ce_iff.mpr
    apply ((ce_iff.mp r).and (ce_iff.mp u)).congr
    exact fun n => ⟨fun w => (h n).mpr ⟨w.1,y n w.2⟩,fun z => ⟨((h n).mp z).1,x n z⟩⟩
  obtain ⟨V,v,l,m⟩ := cover g a.2 (fun _ e => e)
  exact ⟨g,ce_iff.mpr ((ce_iff.mp v).congr (fun n => ⟨m n,l n⟩))⟩

theorem interval (B : Pred) : Strict B (joined B) ∧ Strict (joined B) (jump B) := by
  refine ⟨⟨leftJoin _ _,fun h => escapes B ((rightJoin _ _).trans h).1⟩,
    (jumpStrict B).1.combine (upper B),fun h => ?_⟩
  have d : Difference B (jump B) := by
    have z : CE B zero := ce_iff.mpr ((basic (P.const false)).congr (fun _ => by simp [zero]))
    exact ⟨_,_,jumpCE B,z,fun _ => by simp [zero]⟩
  exact (jumpStrict B).2 (noNew d h)

theorem exclude {F : Pred} (h : Projects F) :
    ¬ (Reduces F (joined second) ∧ Reduces (joined second) F) := by
  rintro ⟨x,y⟩
  obtain ⟨D,d,r,n⟩ := h.below (fun a => (interval second).1.2 (y.trans a))
  exact n (noNew d (r.trans x))

end TLCA18.Generic
