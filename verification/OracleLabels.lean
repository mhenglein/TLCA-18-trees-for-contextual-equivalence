import ActiveHard

/-! A uniform lower bound for *every* total discrete reader of an
exact tree. Only its correctness against the reference on closed
terms is needed. The two searches use primitive recursive inputs. -/
namespace TLCA18.Ber
open Interaction T Index Levels

variable {S : Nat → Prop}

theorem complement₂ (h : Pi₂ S) : Pi₃ (fun n => ¬ S n) := by
  obtain ⟨f,a,e⟩ := normal₂.mp h
  apply normal₃.mpr
  refine ⟨fun n _ j k => !(f n j k),?_,?_⟩
  · exact (a.comp (P.self.fst.mk P.self.snd.snd)).neg
  · intro n
    simp only [e]
    constructor
    · intro z _
      apply Classical.byContradiction
      intro bad
      exact z (fun j => Classical.byContradiction (fun d =>
        bad ⟨j,fun k => by simp [show f n j k = false from
          Bool.eq_false_iff.mpr (fun t => d ⟨k,t⟩)]⟩))
    · intro x d
      obtain ⟨j,w⟩ := x 0
      obtain ⟨k,t⟩ := d j
      simpa [t] using w k

theorem higher₃ (h : Pi₃ S) : Pi₄ S := by
  obtain ⟨f,a,e⟩ := normal₃.mp h
  apply normal₄.mpr
  refine ⟨fun n i j k _ => f n i j k,?_,?_⟩
  · exact a.applyAt P.self.fst P.self.snd.fst P.self.snd.snd.fst P.self.snd.snd.snd.fst
  · intro n; simp [accepts,e,TrueRows]

theorem complement₃ (h : Pi₃ S) : Pi₄ (fun n => ¬ S n) := by
  obtain ⟨f,a,e⟩ := normal₃.mp h
  apply normal₄.mpr
  refine ⟨fun n _ j k l => !(f n j k l),?_,?_⟩
  · exact (a.applyAt P.self.fst P.self.snd.snd.fst P.self.snd.snd.snd.fst
      P.self.snd.snd.snd.snd).neg
  · intro n
    rw [e]
    constructor
    · intro z _
      apply Classical.byContradiction
      intro bad
      apply z
      intro j
      apply Classical.byContradiction
      intro d
      apply bad
      refine ⟨j,fun k => ?_⟩
      apply Classical.byContradiction
      exact fun m => d ⟨k,fun l => by
        cases t : f n j k l with
        | false => exact (m ⟨l,by simp [t]⟩).elim
        | true => rfl⟩
    · intro x d
      obtain ⟨j,w⟩ := x 0
      obtain ⟨k,t⟩ := d j
      obtain ⟨l,v⟩ := w k
      simp [t] at v

def Lower (level : (Nat → Prop) → Prop) (E : T → T → Prop) :=
  ∀ {U}, level U → ∃ g, PR g ∧ ∀ n, (read (g n) : T).Closed ∧ (U n ↔ AtFixed E (g n))

variable {E : T → T → Prop} {α : Type} {labelAt : T → Nat → α}

/-- Completeness on all closed inputs is more than this lemma requires. -/
def ExactAt (E : T → T → Prop) (labelAt : T → Nat → α) :=
  ∀ p : T, p.Closed → (E p reference ↔ ∀ i, labelAt p i = labelAt reference i)

def Witness (S : Nat → Prop) (labelAt : T → Nat → α) :=
  ∃ g, PR g ∧ ∀ n, (read (g n) : T).Closed ∧
    (S n ↔ ∃ i, labelAt (read (g n)) i ≠ labelAt reference i)

def DecidedBySearches (S : Nat → Prop) (labelAt : T → Nat → α) :=
  Witness S labelAt ∧ Witness (fun n => ¬ S n) labelAt

theorem mismatch (a : ExactAt E labelAt) {U : Nat → Prop} (g) (p : PR g)
    (k : ∀ n, (read (g n) : T).Closed ∧ (U n ↔ AtFixed E (g n))) :
    Witness (fun n => ¬ U n) labelAt := by
  refine ⟨g,p,fun n => ⟨(k n).1,?_⟩⟩
  simp only [(k n).2,AtFixed,a _ (k n).1]
  constructor
  · intro h
    exact Classical.byContradiction fun z => h (fun i =>
      Classical.byContradiction (fun v => z ⟨i,v⟩))
  · exact fun ⟨i,v⟩ h => v (h i)

theorem searches {level} (a : ExactAt E labelAt) (h : Lower level E)
    (x : level S) (y : level (fun n => ¬ S n)) : DecidedBySearches S labelAt := by
  obtain ⟨g,p,k⟩ := h x
  obtain ⟨t,q,w⟩ := h y
  exact ⟨by simpa only [Classical.not_not] using mismatch a t q w,mismatch a g p k⟩

theorem secondJump (a : ExactAt E labelAt) (h : E = Same ∨ E = NamedEquiv Top)
    (s : Pi₂ S) : DecidedBySearches S labelAt := by
  refine searches (level := Pi₃) a ?_ (normal₃.mpr (normal₂.mp s).lift) (complement₂ s)
  intro U k
  obtain ⟨_,p,d⟩ := simultaneous k
  rcases h with rfl|rfl
  · exact ⟨_,p,fun n => ⟨(d n).1,(d n).2.1⟩⟩
  · exact ⟨_,p,fun n => ⟨(d n).1,(d n).2.2⟩⟩

theorem thirdJump (a : ExactAt E labelAt) (h : E = NamedEquiv (SA AnyArg) ∨
    E = NamedEquiv HA ∨ ∃ X : T → Prop, X ident ∧ (∀ t, X t → Normal t) ∧
      E = NamedEquiv (SA X)) (s : Pi₃ S) : DecidedBySearches S labelAt := by
  refine searches (level := Pi₄) a ?_ (higher₃ s) (complement₃ s)
  intro U k
  obtain ⟨_,p,d⟩ := simultaneous₄ k
  rcases h with rfl|rfl|⟨X,x,y,rfl⟩
  · exact ⟨_,p,fun n => ⟨(d n).1,(d n).2.1⟩⟩
  · exact ⟨_,p,fun n => ⟨(d n).1,(d n).2.2.1⟩⟩
  · exact ⟨_,p,fun n => ⟨(d n).1,(d n).2.2.2 X x y⟩⟩

end TLCA18.Ber
