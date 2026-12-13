import OracleBase

/-! Effective access to finite answer lists. -/
namespace TLCA18.Oracle
open Index

def lookup (l : List Nat) (i : Nat) := l[i]?.getD 0

variable {α : Type} [Enc α] {l : α → List Nat} {i : α → Nat}

theorem lengthP (a : P l) : P (fun x => (l x).length) := by
  have e (t : List Nat) : t.length = t.foldr (fun _ r => r+1) 0 := by
    induction t <;> simp_all
  simp only [e]
  exact P.foldList (f := fun _ _ r => r+1) a (P.const 0) (P.self.snd.snd.plus (P.const 1))

theorem lookupP (a : P l) (b : P i) : P (fun x => lookup (l x) (i x)) := by
  have tail (t : List Nat) : (read (R (code t - 1)) : List Nat) = t.tail := by
    cases t with
    | nil => exact recover ([] : List Nat)
    | cons => simp
  have step : P (fun p : List Nat × Nat × List Nat => p.2.2.tail) := by
    simp only [← tail]
    exact (P.self.snd.snd.encode.minus (P.const 1)).rightN.decode
  have d := P.iter (u := fun t : List Nat => fun n => t.drop n)
    (s := fun _ _ t => t.tail) (by simpa only [List.drop_zero] using
      (P.self : P (fun t : List Nat => t))) step (fun t n => List.tail_drop.symm)
  have top (t : List Nat) : L (code t - 1) = lookup t 0 := by
    cases t with
    | nil => rfl
    | cons => simp [lookup]
  have h := ((d.comp (a.mk b)).encode.minus (P.const 1)).leftN
  simpa only [top,lookup,List.getElem?_drop,Nat.add_zero] using h

@[simp] theorem length_prefix (B : Pred) (k : Nat) : (prefixOf B k).length = k := by
  simp [prefixOf]

theorem lookup_prefix {B : Pred} {k i : Nat} (h : i < k) :
    lookup (prefixOf B k) i = code (Degree.bit (B i)) := by
  simp [prefixOf,lookup,List.getElem?_range h]

def cut (l : List Nat) (n : Nat) := (List.range n).map (lookup l)

theorem cutP (a : P l) (b : P i) : P (fun x => cut (l x) (i x)) :=
  P.map (f := fun x => lookup (l x)) b.range (lookupP (a.comp P.self.fst) P.self.snd)

theorem cut_prefix {B : Pred} {k n : Nat} (h : n ≤ k) :
    cut (prefixOf B k) n = prefixOf B n :=
  List.map_congr_left (fun _ g => lookup_prefix (Nat.lt_of_lt_of_le (List.mem_range.mp g) h))

end TLCA18.Oracle
