import OracleJump

/-! The two directions of Post's theorem used by the construction.
To remove a jump, approximate each finite prefix from below. The stage
at which a proposed prefix stops changing need not be computable. -/
namespace TLCA18.Oracle
open Index

variable {A B D : Pred}

def guess (g : Test Nat) (k : Nat) (l : List Nat) :=
  (List.range k).map fun i => code (g (i,l))

theorem guessP {α : Type} [Enc α] {g : Test Nat} {n : α → Nat} {z : α → List Nat}
    (u : P g) (k : P n) (v : P z) : P (fun x => guess g (n x) (z x)) :=
  P.map (f := fun x i => code (g (i,z x))) k.range
    (u.comp (P.self.snd.mk (v.comp P.self.fst))).encode

theorem approximate (h : CE B D) :
    ∃ g : Test Nat, P g ∧ ∀ k, ∃ t, ∀ s, t ≤ s →
      guess g k (prefixOf B s) = prefixOf D k := by
  obtain ⟨g,p,a,b⟩ := ce_iff.mp h
  refine ⟨g,p,fun k => ?_⟩
  have fixes (i : Nat) : ∃ t, ∀ s, t ≤ s →
      g (i,prefixOf B s) = Degree.bit (D i) := by
    by_cases v : D i
    · rw [(Degree.bit_true _).mpr v]
      exact b i v
    · rw [(Degree.bit_false _).mpr v]
      exact ⟨0,fun s _ => Bool.eq_false_iff.mpr fun q => v (a i s q)⟩
  obtain ⟨t,w⟩ := uniform (q := fun i s => g (i,prefixOf B s) = Degree.bit (D i))
    k (fun i _ => fixes i)
  exact ⟨t,fun s d => List.map_congr_left fun i r =>
    congrArg code (w s d i (List.mem_range.mp r))⟩

/-- Guess a prefix length k and a stabilization threshold t.
A later failure of this test can be enumerated in B. -/
theorem lower (h : CE D A) (d : CE B D) :
    ∃ V, CE B V ∧ ∀ x, A x ↔ ∃ y, ¬ V (pair x y) := by
  obtain ⟨f,p,a,b⟩ := ce_iff.mp h
  obtain ⟨g,u,q⟩ := approximate d
  let fail := fun z : Nat × List Nat =>
    decide (R (R z.1) - z.2.length = 0) && !f (L z.1,guess g (L (R z.1)) z.2)
  have ok : P fail := by
    unfold fail
    apply P.conj
    · numeric [lengthP]
    apply P.neg
    apply p.comp
    numeric [guessP u]
  refine ⟨fun n => ∃ s, fail (n,prefixOf B s) = true,
    ce_iff.mpr (finiteTest ok (fun _ => Iff.rfl)),fun x => ?_⟩
  simp only [fail,left,right,length_prefix,Bool.and_eq_true,decide_eq_true_eq,
    Bool.not_eq_true',Nat.sub_eq_zero_iff_le]
  constructor
  · intro r
    obtain ⟨k,c⟩ := b x r
    obtain ⟨t,w⟩ := q k
    refine ⟨pair k t,?_⟩
    simp only [left,right]
    rintro ⟨s,v,y⟩
    rw [w s v,c k (Nat.le_refl _)] at y
    contradiction
  · rintro ⟨y,r⟩
    obtain ⟨t,w⟩ := q (L y)
    apply a x (L y)
    have v := w (max t (R y)) (Nat.le_max_left _ _)
    rw [← v]
    exact Classical.byContradiction fun h => r ⟨_,Nat.le_max_right _ _,Bool.eq_false_iff.mpr h⟩

theorem ground (h : CE zero A) :
    ∃ f : Nat × Nat → Bool, P f ∧ ∀ x, A x ↔ ∃ t, f (x,t) = true := by
  obtain ⟨g,p,a,b⟩ := ce_iff.mp h
  have z : P (prefixOf zero) := by
    unfold prefixOf
    exact P.map (f := fun _ _ => code (Degree.bit False)) P.self.range (P.const _)
  refine ⟨_,p.comp (P.self.fst.mk (z.comp P.self.snd)),fun x => ⟨fun v => ?_,?_⟩⟩
  · obtain ⟨k,u⟩ := b x v
    exact ⟨k,u k (Nat.le_refl _)⟩
  · rintro ⟨t,y⟩; exact a x t y

theorem sigmaThree (h : CE second A) : Pi₃ (neg A) := by
  obtain ⟨U,d,e⟩ := lower h (jumpCE (jump zero))
  obtain ⟨V,r,w⟩ := lower d (jumpCE zero)
  obtain ⟨f,k,u⟩ := ground r
  refine normal₃.mpr ⟨fun n i j t => !f (pair (pair n i) j,t),?_,fun x => ?_⟩
  · exact (k.comp (((P.self.fst.pairing P.self.snd.fst).pairing P.self.snd.snd.fst).mk
      P.self.snd.snd.snd)).neg
  · simp [neg,e,w,u,Levels.TrueRows]

theorem piTwo (p : Pi₂ A) : Reduces A second := by
  obtain ⟨f,k,u⟩ := normal₂.mp p
  let Y : Pred := fun n => ∃ t, f (L n) (R n) t = true
  have y : CE zero Y := by
    apply ce_iff.mpr
    exact project (q := fun n t => f (L n) (R n) t = true)
      (basic (k.comp (P.self.fst.leftN.mk (P.self.fst.rightN.mk P.self.snd))))
  have d : CE (jump zero) (neg A) := by
    apply ce_iff.mpr
    apply (project (q := fun n i => ¬ Y (pair n i))
      ((ce_iff.mp y.leJump.2).comp (P.self.fst.pairing P.self.snd))).congr
    intro x
    simp [neg,u,Complexity.Total,Y]
  have z : neg (neg A) = A := by funext x; simp [neg]
  exact z ▸ d.leJump.flip

end TLCA18.Oracle
