import TuringBound
import MarkExposure

/-! Once the oracle supplies the finitely many mark answers on a
path, only the searches for exposure depend on the context. -/
namespace TLCA18.PathOracle
open Interaction T Index Degree Oracle

def bits (m : Bank) : Pred := fun i => MarkAnswer m (m.term i)

def allowed (m : Bank) (t : T) := decide (t = ident) || flag m t

theorem allowedP (m) : P (allowed m) :=
  (P.self.test (P.const ident)).disj (flagP m)

theorem hits (m t) : allowed m t = true ↔ markSet m t := by
  simp [allowed,markSet,target]

def evidence (m : Bank) (i : Nat) (p : T) (w : Witness) :=
  decide (w.1 ∈ wave (m.term i) w.2.2.1) && w.2.1.all (allowed m) &&
    decide (markSpine w.1 w.2.1 ∈ wave p w.2.2.2)

def seenAt (m : Bank) (i : Nat) (p : T) (s : Nat) :=
  (List.range (s+1)).any fun n => evidence m i p (read n)

theorem evidence_iff {m i p} :
    markExposed m i p ↔ ∃ n, evidence m i p (read n) = true := by
  simp only [evidence,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,hits]
  constructor
  · rintro ⟨u,l,d,g,r⟩
    obtain ⟨a,x⟩ := wave_complete d
    obtain ⟨b,y⟩ := wave_complete r
    refine ⟨code (u,l,a,b),?_⟩
    rw [Index.recover]
    exact ⟨⟨x,g⟩,y⟩
  · rintro ⟨_,⟨x,g⟩,y⟩
    exact ⟨_,_,wave_sound x,g,wave_sound y⟩

theorem seenP (m : Bank) :
    P (fun z : Nat × T × Nat => seenAt m z.1 z.2.1 z.2.2) := by
  have r : P (fun z : T × List T => markSpine z.1 z.2) := by
    apply P.foldList (f := fun _ a b => b ⬝ a) P.self.snd P.self.fst
    numeric []
  have h : P (fun z : Nat × T × Witness => evidence m z.1 z.2.1 z.2.2) :=
    ((P.self.snd.snd.fst.mem ((m.eff.comp P.self.fst).waveN P.self.snd.snd.snd.snd.fst)).conj
      (P.self.snd.snd.snd.fst.all ((allowedP m).comp P.self.snd))).conj
        ((r.comp (P.self.snd.snd.fst.mk P.self.snd.snd.snd.fst)).mem
          (P.self.snd.fst.waveN P.self.snd.snd.snd.snd.snd))
  unfold seenAt
  apply P.any (P.self.snd.snd.plus (P.const 1)).range
  exact h.comp (P.self.fst.fst.mk (P.self.fst.snd.fst.mk P.self.snd.decode))

theorem stable (m i p) :
    ∃ t, ∀ s, t ≤ s → seenAt m i p s = bit (markExposed m i p) := by
  by_cases h : markExposed m i p
  · obtain ⟨n,d⟩ := evidence_iff.mp h
    refine ⟨n,fun s z => ?_⟩
    rw [(bit_true _).mpr h]
    exact List.any_eq_true.mpr ⟨n,List.mem_range.mpr (Nat.lt_succ_of_le z),d⟩
  · refine ⟨0,fun s _ => ?_⟩
    rw [(bit_false _).mpr h]
    apply Bool.eq_false_iff.mpr
    intro g
    obtain ⟨_,_,d⟩ := List.any_eq_true.mp g
    exact h (evidence_iff.mpr ⟨_,d⟩)

def changeAt (m : Bank) (e : Edge) (z : List Nat) (c s : Nat) :=
  (marked m e && (seenAt m (a e) (plug c (src e)) s &&
    seenAt m (b e) (plug c (dst e)) s)) &&
  !(decide (lookup z (a e) = lookup z (b e)))

def count (m : Bank) (l : Path) (z : List Nat) (c s : Nat) :=
  l.foldr (fun e r => if changeAt m e z c s then 1 - r else r) 0

def bound (l : Path) := l.foldr (fun e r => max (max (a e) (b e) + 1) r) 0

def equalAt (m : Bank) (p q : T) (c : Nat) :=
  MarkAnswer m (plug c p) ↔ MarkAnswer m (plug c q)

variable {m : Bank} {p q : T} {l : Path} {e : Edge} {k : Nat}

theorem edgeLimit (v : valid m e = true) (ra : a e < k) (rb : b e < k) (c : Nat) :
    ∃ t, ∀ s, t ≤ s → changeAt m e (prefixOf (bits m) k) c s =
      bit (¬ equalAt m (src e) (dst e) c) := by
  obtain ⟨i,x⟩ := stable m (a e) (plug c (src e))
  obtain ⟨j,y⟩ := stable m (b e) (plug c (dst e))
  refine ⟨max i j,fun s h => ?_⟩
  rw [changeAt,x s (by omega),y s (by omega),lookup_prefix ra,lookup_prefix rb]
  apply Bool.eq_iff_iff.mpr
  have inj (u v : Bool) : code u = code v ↔ u = v := ⟨Enc.inj,congrArg code⟩
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,bit_true,
    inj,equalBits]
  by_cases w : marked m e = true
  · have r : Link m (a e) (b e) (src e) (dst e) := by
      simp only [marked,Bool.and_eq_true,decide_eq_true_eq] at w
      rw [w.1,w.2]
      exact Link.wrap (.mark .refl .refl) _
    simp only [w,true_and,and_assoc]
    exact (r.fill (Ber.context (read c)) id).markDiff.symm
  · have u : equalAt m (src e) (dst e) c := by
      simp only [valid,w,Bool.or_eq_true,Bool.false_eq_true,false_or,decide_eq_true_eq] at v
      rcases v with d|d
      · exact markInvariant ((Ber.context (read c)).red id (wave_sound d))
      · exact (markInvariant ((Ber.context (read c)).red id (wave_sound d))).symm
    simp [w,u]

theorem limit (h : check m p q l = true) (d : bound l ≤ k) (c : Nat) :
    ∃ t, ∀ s, t ≤ s → count m l (prefixOf (bits m) k) c s =
      code (bit (¬ equalAt m p q c)) := by
  induction l generalizing p with
  | nil =>
    obtain rfl := Degree.nil.mp h
    rw [(bit_false _).mpr (by simp [equalAt])]
    exact ⟨0,fun _ _ => rfl⟩
  | cons e l ih =>
    obtain ⟨rfl,v,g⟩ := Degree.cons.mp h
    change max (max (a e) (b e) + 1) (bound l) ≤ k at d
    obtain ⟨i,x⟩ := edgeLimit v (k := k) (by omega) (by omega) c
    obtain ⟨j,y⟩ := ih g (by omega)
    refine ⟨max i j,fun s z => ?_⟩
    simp only [count,List.foldr_cons,x s (by omega)]
    unfold count at y
    rw [y s (by omega)]
    exact cancellation _ _ _

abbrev Args := Edge × List Nat × Nat × Nat

theorem changeP (m : Bank) :
    P (fun z : Args => changeAt m z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have obs {i : Args → Nat} {p : Args → T} (h : P i) (v : P p) :
      P (fun z => seenAt m (i z) (plug z.2.2.1 (p z)) z.2.2.2) :=
    (seenP m).comp (h.mk ((plugP.comp (P.self.snd.snd.fst.mk v)).mk P.self.snd.snd.snd))
  have x : P (fun z : Args => a z.1) := P.self.fst.snd.snd.fst
  have y : P (fun z : Args => b z.1) := P.self.fst.snd.snd.snd.fst
  exact (((markedP m).comp P.self.fst).conj ((obs x P.self.fst.fst).conj
    (obs y P.self.fst.snd.fst))).conj
      ((lookupP P.self.snd.fst x).test (lookupP P.self.snd.fst y)).neg

theorem countP (m : Bank) : P (fun z : Path × List Nat × Nat × Nat =>
    count m z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold count
  apply P.foldList (f := fun (z : Path × List Nat × Nat × Nat) e r =>
    if changeAt m e z.2.1 z.2.2.1 z.2.2.2 then 1-r else r) P.self.fst (P.const 0)
  exact ((changeP m).comp (P.self.snd.fst.mk P.self.fst.snd)).select
    ((P.const 1).minus P.self.snd.snd) P.self.snd.snd

theorem boundP : P bound := by
  apply P.foldList (f := fun _ e r => max (max (a e) (b e) + 1) r) P.self (P.const 0)
  unfold a b
  numeric []

end TLCA18.PathOracle
