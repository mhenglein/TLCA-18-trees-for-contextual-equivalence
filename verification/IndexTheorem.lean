import SingleSearch

/-! Unconditional statements on natural numbers. The decision program
and the parameter are interpreted without a termination promise. -/
namespace TLCA18.Index
open Interaction T Classification

def BooleanIndex (e : Nat) := ∀ n, Run e n 0 ∨ Run e n 1
def X (e : Nat) (t : T) := Run e (code t) 1
def ReturnsAt (e : Nat) := BooleanIndex e ∧ Returns (X e)
def RecoversAt (e : Nat) := BooleanIndex e ∧ Recovers (X e)

theorem bit_iff {e} : programs.Decider e ↔ BooleanIndex e := by
  simp only [Numbering.Decider,programs,BooleanIndex,exactRun]

theorem set_eq (e : Nat) : programs.Accept e = X e :=
  funext fun _ => propext exactRun

theorem recovery_eq : programs.Recovery = RecoversAt := by
  funext e
  simp only [Numbering.Recovery,Numbering.RecoversAt,bit_iff,set_eq,RecoversAt]

theorem returns_eq : programs.Return = ReturnsAt := by
  funext e
  simp only [Numbering.Return,bit_iff,set_eq,ReturnsAt]

theorem recovery_complete : Complete₃ RecoversAt := recovery_eq ▸ programs.recovery_complete

theorem return_complete : Complete₂ ReturnsAt := returns_eq ▸ programs.return_complete

theorem enumerable_complete : Complete₃ (fun e => Recovers (X e)) := by
  have eq : programs.RecoversAt = fun e => Recovers (X e) :=
    funext fun e => congrArg Recovers (set_eq e)
  exact eq ▸ programs.enumerable_complete

/-- Strong form of hardness. In particular both the map of indices and
the membership function at every output are primitive recursive. -/
theorem promised {S : Nat → Prop} (s : Pi₃ S) :
    ∃ g, PR g ∧ ∀ n, BooleanIndex (g n) ∧
      (∃ b, PR b ∧ ∀ x, Run (g n) x (b x)) ∧ Returns (X (g n)) ∧
      (S n ↔ Recovers (X (g n))) := by
  obtain ⟨g,k,d⟩ := programs.hard₃ s
  refine ⟨g,k,fun n => ?_⟩
  obtain ⟨⟨a,⟨b,p,r⟩,u⟩,v⟩ := d n
  rw [← set_eq]
  exact ⟨bit_iff.mp a,⟨b,p,fun x => exactRun.mp (r x)⟩,u,v⟩

theorem termination :
    ∃ g, PR g ∧ ∀ e, BooleanIndex (g e) ∧
      ((∀ x, ∃ y, Run e x y) ↔ ReturnsAt (g e)) ∧
      ((∀ x, ∃ y, Run e x y) ↔ RecoversAt (g e)) := by
  obtain ⟨g,k,u⟩ := programs.totality_reduction
  refine ⟨g,k,fun e => ?_⟩
  obtain ⟨a,_,b,c⟩ := u e
  have h : programs.HaltsEverywhere e ↔ ∀ x, ∃ y, Run e x y := by
    simp only [Numbering.HaltsEverywhere,programs,exactRun]
  rw [← returns_eq,← recovery_eq]
  exact ⟨bit_iff.mp a,h.symm.trans b,h.symm.trans c⟩

/-- A divergent index and a rejecting index have the same positive
observations. Their totality behavior differs. -/
theorem partial_control :
    ∃ e d, (∀ x y, ¬ Run e x y) ∧ ¬ BooleanIndex e ∧
      (∀ x, Run d x 0) ∧ BooleanIndex d ∧ X e = X d := by
  obtain ⟨e,k⟩ := Scheme.expresses (PR.const 0)
  have empty (x y) : ¬ Run e x y := by
    rintro ⟨n,b,_⟩
    rw [k] at b
    contradiction
  obtain ⟨g,_,u⟩ := specialize (PR.const 0)
  have rejects (x) := u 0 x
  refine ⟨e,g 0,empty,fun h => (h 0).elim (empty _ _) (empty _ _),
    rejects,fun x => .inl (rejects x),?_⟩
  funext p
  exact propext ⟨fun a => (empty _ _ a).elim,
    fun a => (Nat.zero_ne_one (deterministic (rejects _) a)).elim⟩

theorem opposite_answers :
    (∃ e, BooleanIndex e ∧ Returns (X e) ∧ Recovers (X e)) ∧
    (∃ e, BooleanIndex e ∧ Returns (X e) ∧ ¬ Recovers (X e)) := by
  obtain ⟨p,⟨a,_,b⟩,_,c⟩ := programs.positive_control
  obtain ⟨q,⟨d,_,f⟩,g⟩ := programs.negative_control
  exact ⟨⟨p,bit_iff.mp a,set_eq _ ▸ b,set_eq _ ▸ c⟩,⟨q,bit_iff.mp d,set_eq _ ▸ f,set_eq _ ▸ g⟩⟩

end TLCA18.Index
