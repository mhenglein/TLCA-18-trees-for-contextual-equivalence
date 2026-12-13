import DegreeLimit

/-! Parity concerns changes of answer along a certificate in one
fixed context, regardless of how many times that context uses the hole. -/
namespace TLCA18.Degree
open Interaction T Index Ber

def toggle (m : Bank) (e : Edge) (c k s : Nat) :=
  (marked m e && (observed m (a e) (plug c (src e)) s &&
    observed m (b e) (plug c (dst e)) s)) &&
  !(decide (approx (m.term (a e)) k s = approx (m.term (b e)) k s))

def parity (m : Bank) (l : Path) (c k s : Nat) :=
  l.foldr (fun e r => if toggle m e c k s then 1 - r else r) 0

def same (m : Bank) (p q : T) (c : Nat) := Answer m (plug c p) ↔ Answer m (plug c q)

variable {m : Bank} {p q : T} {l : Path} {e : Edge}

theorem equalBits (A B) : bit A = bit B ↔ (A ↔ B) :=
  ⟨fun h => (bit_true A).symm.trans (by rw [h,bit_true]),bit_congr⟩

theorem toggleLimit (h : valid m e = true) :
    Settles (toggle m e) (fun c => bit (¬ same m (src e) (dst e) c)) := by
  have z := ((Settles.const (fun _ => marked m e)).combine
    ((exposureLimit m (a e) (src e)).combine (exposureLimit m (b e) (dst e)) Bool.and)
    Bool.and).combine ((rootLimit (m.term (a e))).combine (rootLimit (m.term (b e)))
      (fun u v => !(decide (u = v)))) Bool.and
  refine Eq.mp (congrArg (Settles (toggle m e)) ?_) z
  funext c
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,bit_true,equalBits]
  by_cases w : marked m e = true
  · have r : Link m (a e) (b e) (src e) (dst e) := by
      simp only [marked,Bool.and_eq_true,decide_eq_true_eq] at w
      rw [w.1,w.2]
      exact Link.wrap (.mark .refl .refl) _
    simp only [w,true_and,and_assoc]
    exact (r.fill (context (read c)) id).diff.symm
  · have y : same m (src e) (dst e) c := by
      simp only [valid,w,Bool.or_eq_true,Bool.false_eq_true,false_or,decide_eq_true_eq] at h
      rcases h with d|d
      · exact invariant ((context (read c)).red id (wave_sound d))
      · exact (invariant ((context (read c)).red id (wave_sound d))).symm
    simp [w,y]

theorem cancellation (A B C : Prop) :
    (if bit (¬ (A ↔ B)) then 1 - code (bit (¬ (B ↔ C))) else code (bit (¬ (B ↔ C)))) =
      code (bit (¬ (A ↔ C))) := by
  by_cases a : A <;> by_cases b : B <;> by_cases c : C <;> simp [bit,a,b,c] <;> rfl

theorem pathLimit (h : check m p q l = true) :
    Settles (parity m l) (fun c => code (bit (¬ same m p q c))) := by
  induction l generalizing p with
  | nil =>
    obtain rfl := nil.mp h
    have z : (fun c => code (bit (¬ same m q q c))) = (fun _ : Nat => 0) := by
      funext c
      rw [(bit_false _).mpr (by simp [same])]
      rfl
    rw [z]
    exact Settles.const _
  | cons e l ih =>
    obtain ⟨rfl,v,g⟩ := cons.mp h
    have j := (toggleLimit v).combine (ih g) (fun z n => if z then 1 - n else n)
    exact Eq.mp (congrArg (Settles (parity m (e::l))) (funext fun _ => cancellation _ _ _)) j

abbrev Inputs := Edge × Nat × Nat × Nat

theorem toggleP (m : Bank) :
    P (fun z : Inputs => toggle m z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have obs {i : Inputs → Nat} {p : Inputs → T} (h : P i) (v : P p) :
      P (fun z => observed m (i z) (plug z.2.1 (p z)) z.2.2.2) :=
    (observedP m).comp (h.mk ((plugP.comp (P.self.snd.fst.mk v)).mk P.self.snd.snd.snd))
  have ap {i : Inputs → Nat} (h : P i) :
      P (fun z => approx (m.term (i z)) z.2.2.1 z.2.2.2) :=
    approxP.comp ((m.eff.comp h).mk P.self.snd.snd)
  have x : P (fun z : Inputs => a z.1) := P.self.fst.snd.snd.fst
  have y : P (fun z : Inputs => b z.1) := P.self.fst.snd.snd.snd.fst
  exact (((markedP m).comp P.self.fst).conj ((obs x P.self.fst.fst).conj
    (obs y P.self.fst.snd.fst))).conj ((ap x).test (ap y)).neg

theorem parityP (m : Bank) :
    P (fun z : Path × Three => parity m z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold parity
  apply P.foldList (f := fun (z : Path × Three) e r =>
    if toggle m e z.2.1 z.2.2.1 z.2.2.2 then 1 - r else r) P.self.fst (P.const 0)
  exact ((toggleP m).comp (P.self.snd.fst.mk P.self.fst.snd)).select
    ((P.const 1).minus P.self.snd.snd) P.self.snd.snd

end TLCA18.Degree
