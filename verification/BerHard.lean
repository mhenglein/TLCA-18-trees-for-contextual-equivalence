import TopResult
import RealPR

/-! The very same input term and the very same fixed reference work
for both questions. No code of the source predicate occurs in the reference. -/
namespace TLCA18.Ber
open Interaction T Index Realizer

def AtFixed (E : T → T → Prop) (n : Nat) := E (read n) reference
def AtPair (E : T → T → Prop) (n : Nat) := E (read (L n)) (read (R n))

theorem simultaneous {S} (h : Pi₃ S) :
    ∃ g, PR g ∧ ∀ n, (read (g n) : T).Closed ∧
      (S n ↔ AtFixed Same (g n)) ∧ (S n ↔ AtFixed (NamedEquiv Top) (g n)) := by
  obtain ⟨F,m,z⟩ := normal₃.mp h
  obtain ⟨f,a,d⟩ := realTest (f := signals F) (eventP m)
  obtain ⟨s,b,u⟩ := Real.succ
  refine ⟨_,(sourceP f s).encode.num,fun n => ?_⟩
  simp only [AtFixed,Index.recover]
  exact ⟨streamClosed (genClosed (a.app (Coding.churchClosed n)) b) b u 0,
    (z n).trans (sourceSame a d b u n).symm,(z n).trans (sourceTop a d b u n).symm⟩

theorem compareBoth (E : T → T → Prop)
    (limit : ∀ {a b : Nat → T}, P a → P b → Pi₃ (fun n => E (a n) (b n)))
    (hard : ∀ {S}, Pi₃ S → ∃ g, PR g ∧ ∀ n, S n ↔ AtFixed E (g n)) :
    Kleene.Complete₃ (AtFixed E) ∧ Kleene.Complete₃ (AtPair E) := by
  rw [Kleene.eq₃]
  refine ⟨⟨limit P.self.decode (P.const reference),?_⟩,
    ⟨limit P.self.leftN.decode P.self.rightN.decode,?_⟩⟩
  · intro S h
    obtain ⟨_,a,z⟩ := hard h
    exact ⟨_,a.computable,z⟩
  · intro S h
    obtain ⟨_,a,z⟩ := hard h
    refine ⟨_,(a.mk (PR.const (code reference))).computable,fun n => (z n).trans ?_⟩
    simp [AtFixed,AtPair]

theorem topComplete :
    Kleene.Complete₃ (AtFixed (NamedEquiv Top)) ∧ Kleene.Complete₃ (AtPair (NamedEquiv Top)) := by
  apply compareBoth _ topUpper
  intro S h
  obtain ⟨_,a,k⟩ := simultaneous h
  exact ⟨_,a,fun n => (k n).2.2⟩

theorem emptyComplete :
    Kleene.Complete₃ (AtFixed (NamedEquiv (SA (fun _ => False)))) ∧
    Kleene.Complete₃ (AtPair (NamedEquiv (SA (fun _ => False)))) := by
  have eq : NamedEquiv (SA (fun _ => False)) = NamedEquiv Top :=
    funext fun p => funext fun q => propext (emptyTop p q)
  rw [eq]
  exact topComplete

end TLCA18.Ber
