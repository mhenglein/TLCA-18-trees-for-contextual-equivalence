import SeriesExposure
import SeriesWrap

/-! On a checked path the only possible changes are exposed cell
replacements. Parity is computed with a fixed finite prefix of cell
bits. For each context the remaining searches eventually stabilize. -/
namespace TLCA18.Series
open Interaction T Index Degree Oracle

def cellBits (w : System) : Pred := fun i => AnswerX w (w.m.term i)

def evidence (w : System) (i : Nat) (p : T) (cert : Witness) :=
  decide (cert.1 ∈ wave (w.m.term i) cert.2.2.1) && cert.2.1.all (decideX w) &&
    decide (markSpine cert.1 cert.2.1 ∈ wave p cert.2.2.2)

def seenAt (w : System) (i : Nat) (p : T) (s : Nat) :=
  (List.range (s+1)).any fun n => evidence w i p (read n)

theorem evidence_iff {w i p} :
    Exposed w i p ↔ ∃ n, evidence w i p (read n) = true := by
  simp only [evidence,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,decideX_spec]
  constructor
  · rintro ⟨u,l,d,g,r⟩
    obtain ⟨a,x⟩ := wave_complete d
    obtain ⟨b,y⟩ := wave_complete r
    refine ⟨code (u,l,a,b),?_⟩
    rw [Index.recover]
    exact ⟨⟨x,g⟩,y⟩
  · rintro ⟨_,⟨x,g⟩,y⟩
    exact ⟨_,_,wave_sound x,g,wave_sound y⟩

theorem seenP (w : System) :
    P (fun z : Nat × T × Nat => seenAt w z.1 z.2.1 z.2.2) := by
  have r : P (fun z : T × List T => markSpine z.1 z.2) := by
    apply P.foldList (f := fun _ a b => b ⬝ a) P.self.snd P.self.fst
    numeric []
  have h : P (fun z : Nat × T × Witness => evidence w z.1 z.2.1 z.2.2) :=
    ((P.self.snd.snd.fst.mem ((w.m.eff.comp P.self.fst).waveN P.self.snd.snd.snd.snd.fst)).conj
      (P.self.snd.snd.snd.fst.all ((decideXP w).comp P.self.snd))).conj
        ((r.comp (P.self.snd.snd.fst.mk P.self.snd.snd.snd.fst)).mem
          (P.self.snd.fst.waveN P.self.snd.snd.snd.snd.snd))
  unfold seenAt
  apply P.any (P.self.snd.snd.plus (P.const 1)).range
  exact h.comp (P.self.fst.fst.mk (P.self.fst.snd.fst.mk P.self.snd.decode))

theorem stable (w i p) :
    ∃ t, ∀ s, t ≤ s → seenAt w i p s = bit (Exposed w i p) := by
  by_cases h : Exposed w i p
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

def changeAt (w : System) (e : Edge) (z : List Nat) (c s : Nat) :=
  (marked w.m e && (seenAt w (a e) (plug c (src e)) s &&
    seenAt w (b e) (plug c (dst e)) s)) &&
  !(decide (lookup z (a e) = lookup z (b e)))

def count (w : System) (l : Path) (z : List Nat) (c s : Nat) :=
  l.foldr (fun e r => if changeAt w e z c s then 1 - r else r) 0


def equalAt (w : System) (p q : T) (c : Nat) :=
  AnswerX w (plug c p) ↔ AnswerX w (plug c q)

variable {w : System} {gate : Gate} {p q : T} {l : Path} {e : Edge} {k : Nat}

theorem edgeLimit (aG : Safe w gate) (v : stepOK w gate e = true) (ra : a e < k) (rb : b e < k) (c : Nat) :
    ∃ t, ∀ s, t ≤ s → changeAt w e (prefixOf (cellBits w) k) c s =
      bit (¬ equalAt w (src e) (dst e) c) := by
  obtain ⟨i,x⟩ := stable w (a e) (plug c (src e))
  obtain ⟨j,y⟩ := stable w (b e) (plug c (dst e))
  refine ⟨max i j,fun s h => ?_⟩
  rw [changeAt,x s (by omega),y s (by omega),lookup_prefix ra,lookup_prefix rb]
  apply Bool.eq_iff_iff.mpr
  have inj (u v : Bool) : code u = code v ↔ u = v := ⟨Enc.inj,congrArg code⟩
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,bit_true,
    inj,equalBits]
  by_cases recognized : marked w.m e = true
  · have r : Link w.m (a e) (b e) (src e) (dst e) := by
      simp only [marked,Bool.and_eq_true,decide_eq_true_eq] at recognized
      rw [recognized.1,recognized.2]
      exact Link.wrap (.mark .refl .refl) _
    simp only [recognized,true_and,and_assoc]
    exact (difference (r.fill (Ber.context (read c)) id)).symm
  · have u : equalAt w (src e) (dst e) c := by
      simp only [stepOK,valid,recognized,Bool.or_eq_true,Bool.and_eq_true,Bool.false_eq_true,
        false_or,decide_eq_true_eq] at v
      rcases v with (d|d)|⟨d,x⟩
      · exact betaX ((Ber.context (read c)).red id (wave_sound d))
      · exact (betaX ((Ber.context (read c)).red id (wave_sound d))).symm
      · exact (named_equiv (.active (parameter w))).mp (swapEq aG d x) (Ber.context (read c))
    simp [recognized,u]

theorem limit (aG : Safe w gate) (h : acceptsPath w gate p q l = true) (d : PathOracle.bound l ≤ k) (c : Nat) :
    ∃ t, ∀ s, t ≤ s → count w l (prefixOf (cellBits w) k) c s =
      code (bit (¬ equalAt w p q c)) := by
  induction l generalizing p with
  | nil =>
    obtain rfl := empty.mp h
    rw [(bit_false _).mpr (by simp [equalAt])]
    exact ⟨0,fun _ _ => rfl⟩
  | cons e l ih =>
    obtain ⟨rfl,v,g⟩ := more.mp h
    change max (max (a e) (b e) + 1) (PathOracle.bound l) ≤ k at d
    obtain ⟨i,x⟩ := edgeLimit aG v (k := k) (by omega) (by omega) c
    obtain ⟨j,y⟩ := ih g (by omega)
    refine ⟨max i j,fun s z => ?_⟩
    simp only [count,List.foldr_cons,x s (by omega)]
    unfold count at y
    rw [y s (by omega)]
    exact cancellation _ _ _

abbrev Args := Edge × List Nat × Nat × Nat

theorem changeP (w : System) :
    P (fun z : Args => changeAt w z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  have obs {i : Args → Nat} {p : Args → T} (h : P i) (v : P p) :
      P (fun z => seenAt w (i z) (plug z.2.2.1 (p z)) z.2.2.2) :=
    (seenP w).comp (h.mk ((plugP.comp (P.self.snd.snd.fst.mk v)).mk P.self.snd.snd.snd))
  have x : P (fun z : Args => a z.1) := P.self.fst.snd.snd.fst
  have y : P (fun z : Args => b z.1) := P.self.fst.snd.snd.snd.fst
  exact (((markedP w.m).comp P.self.fst).conj ((obs x P.self.fst.fst).conj
    (obs y P.self.fst.snd.fst))).conj
      ((lookupP P.self.snd.fst x).test (lookupP P.self.snd.fst y)).neg

theorem countP (w : System) : P (fun z : Path × List Nat × Nat × Nat =>
    count w z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold count
  apply P.foldList (f := fun (z : Path × List Nat × Nat × Nat) e r =>
    if changeAt w e z.2.1 z.2.2.1 z.2.2.2 then 1-r else r) P.self.fst (P.const 0)
  exact ((changeP w).comp (P.self.snd.fst.mk P.self.fst.snd)).select
    ((P.const 1).minus P.self.snd.snd) P.self.snd.snd

end TLCA18.Series
