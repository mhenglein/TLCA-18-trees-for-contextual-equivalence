import MixedProjection
import Obstructions

/-! Even with the empty parameter, an abstraction and a divergent
term can agree. A variable at the head behaves differently. -/
namespace TLCA18.Mixed
open Interaction T Divergent Obstructions

theorem inertGrow (X : T → Prop) : Inert X grow := by
  intro s l a
  rw [growClosed.sub] at a
  exact noActivity X (drop (fun ⟨_,r⟩ => noWeak ⟨_,r,.inr ⟨_,rfl⟩⟩) l a)

theorem inertBeast (X : T → Prop) : Inert X beast := by
  intro s l a
  rw [beast_closed.sub] at a
  exact activeDiverges ((sa_head (beast_stack l)).mp a) ⟨_,unfold_beast.red,.inr ⟨_,rfl⟩⟩

theorem mixedExamples :
    ¬ Weak grow ∧ Weak beast ∧ NamedEquiv (SA (fun _ => False)) grow beast ∧
    Witness (fun _ => False) grow (.var 0) ∧ Witness (fun _ => False) loop beast := by
  have x : Ber.Enumerable (fun _ => False) :=
    ⟨fun _ _ => false,Index.P.const false,by simp⟩
  have a : PassivePair (fun _ => False) grow beast :=
    ⟨inertGrow _,inertBeast _,fun _ _ _ _ _ => by simp [Reaches]⟩
  have w : Weak beast := ⟨_,unfold_beast.red,.inr ⟨_,rfl⟩⟩
  have act : SA (fun _ => False) loop := ⟨_,.refl,.root loop_root⟩
  refine ⟨noWeak,w,a.equivalent,⟨.inl noWeak,separatesNeutral x noWeak ⟨_,.refl,.var 0⟩⟩,
    .inl (activeDiverges act),fun h => ?_⟩
  exact activeDiverges (seesLoop h) w

end TLCA18.Mixed
