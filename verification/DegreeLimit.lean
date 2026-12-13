import DegreeExposure

/-! Two eventual limits. The first threshold works for every context.
The second can depend on both the context and the outer stage. -/
namespace TLCA18.Degree
open Interaction T Index Ber

def Settles {α} (f : Nat → Nat → Nat → α) (v : Nat → α) :=
  ∃ K, ∀ k, K ≤ k → ∀ c, ∃ S, ∀ s, S ≤ s → f c k s = v c

theorem Settles.const {α} (v : Nat → α) : Settles (fun c _ _ => v c) v :=
  ⟨0,fun _ _ _ => ⟨0,fun _ _ => rfl⟩⟩

theorem Settles.combine {α β γ} {f : Nat → Nat → Nat → α} {g : Nat → Nat → Nat → β}
    {v w} (x : Settles f v) (y : Settles g w) (op : α → β → γ) :
    Settles (fun c k s => op (f c k s) (g c k s)) (fun c => op (v c) (w c)) := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  refine ⟨max i j,fun k z c => ?_⟩
  obtain ⟨u,d⟩ := a k (by omega) c
  obtain ⟨v,e⟩ := b k (by omega) c
  exact ⟨max u v,fun s r => by dsimp only; rw [d s (by omega),e s (by omega)]⟩

open Classical in
noncomputable def bit (A : Prop) : Bool := decide A

@[simp] theorem bit_true (A) : bit A = true ↔ A := by simp [bit]
@[simp] theorem bit_false (A) : bit A = false ↔ ¬ A := by simp [bit]
theorem bit_congr {A B} (h : A ↔ B) : bit A = bit B := congrArg bit (propext h)

def approx (p : T) (k s : Nat) :=
  (List.range (k+1)).all fun a => (List.range (s+1)).any fun b => !(topAt p a b)

theorem approx_iff {p k s} : approx p k s = true ↔
    ∀ a, a ≤ k → ∃ b, b ≤ s ∧ !(topAt p a b) = true := by
  simp [approx,List.all_eq_true,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]

theorem rootLimit (p) :
    Settles (fun _ => approx p) (fun _ => bit (Root p)) := by
  by_cases h : Root p
  · refine ⟨0,fun k _ _ => ?_⟩
    obtain ⟨t,z⟩ := Levels.bound (i := k) (P := fun a b => !(topAt p a b) = true)
      (fun a _ => (rootTest _).mp h a)
    refine ⟨t,fun s l => ?_⟩
    rw [(bit_true _).mpr h]
    exact approx_iff.mpr fun a r => by
      obtain ⟨b,v,w⟩ := z a r
      exact ⟨b,Nat.le_trans v l,w⟩
  · have bad : ∃ a, ¬ ∃ b, !(topAt p a b) = true := by
      apply Classical.byContradiction
      exact fun d => h ((rootTest _).mpr fun a => Classical.byContradiction (fun x => d ⟨a,x⟩))
    obtain ⟨a,d⟩ := bad
    refine ⟨a,fun k z _ => ⟨0,fun s _ => ?_⟩⟩
    rw [(bit_false _).mpr h]
    apply Bool.eq_false_iff.mpr
    intro g
    obtain ⟨b,_,v⟩ := approx_iff.mp g a z
    exact d ⟨b,v⟩

abbrev Witness := T × List T × Nat × Nat
def evidence (m : Bank) (i : Nat) (p : T) (w : Witness) :=
  decide (w.1 ∈ wave (m.term i) w.2.2.1) && w.2.1.all (flag m) &&
    decide (spine w.1 w.2.1 ∈ wave p w.2.2.2)
def observed (m : Bank) (i : Nat) (p : T) (s : Nat) :=
  (List.range (s+1)).any fun n => evidence m i p (read n)

theorem evidence_iff {m i p} :
    Exposed m i p ↔ ∃ n, evidence m i p (read n) = true := by
  simp only [evidence,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨u,l,d,g,r⟩
    obtain ⟨a,x⟩ := wave_complete d
    obtain ⟨b,y⟩ := wave_complete r
    refine ⟨code (u,l,a,b),?_⟩
    rw [Index.recover]
    exact ⟨⟨x,g⟩,y⟩
  · rintro ⟨_,⟨x,g⟩,y⟩
    exact ⟨_,_,wave_sound x,g,wave_sound y⟩

def plug (c : Nat) (p : T) := (context (read c)).fill p id

theorem exposureLimit (m i p) :
    Settles (fun c _ => observed m i (plug c p)) (fun c => bit (Exposed m i (plug c p))) := by
  refine ⟨0,fun _ _ c => ?_⟩
  dsimp only
  by_cases h : Exposed m i (plug c p)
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

theorem approxP : P (fun z : T × Nat × Nat => approx z.1 z.2.1 z.2.2) := by
  unfold approx
  apply P.all (P.self.snd.fst.plus (P.const 1)).range
  apply P.any (P.self.fst.snd.snd.plus (P.const 1)).range
  exact (topAtP.comp (P.self.fst.fst.fst.mk (P.self.fst.snd.mk P.self.snd))).neg

theorem evidenceP (m : Bank) :
    P (fun z : Nat × T × Witness => evidence m z.1 z.2.1 z.2.2) := by
  have r : P (fun z : T × List T => spine z.1 z.2) := by
    apply P.foldList (f := fun _ a b => b ⬝ a) P.self.snd P.self.fst
    numeric []
  unfold evidence
  exact ((P.self.snd.snd.fst.mem ((m.eff.comp P.self.fst).waveN P.self.snd.snd.snd.snd.fst)).conj
    (P.self.snd.snd.snd.fst.all ((flagP m).comp P.self.snd))).conj
      ((r.comp (P.self.snd.snd.fst.mk P.self.snd.snd.snd.fst)).mem
        (P.self.snd.fst.waveN P.self.snd.snd.snd.snd.snd))

theorem observedP (m : Bank) :
    P (fun z : Nat × T × Nat => observed m z.1 z.2.1 z.2.2) := by
  unfold observed
  apply P.any (P.self.snd.snd.plus (P.const 1)).range
  exact (evidenceP m).comp (P.self.fst.fst.mk (P.self.fst.snd.fst.mk P.self.snd.decode))

theorem plugP : P (fun z : Nat × T => plug z.1 z.2) :=
  fillP.comp (P.self.fst.decode.mk P.self.snd)

end TLCA18.Degree
