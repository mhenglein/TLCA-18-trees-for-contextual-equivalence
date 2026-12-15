import TwoRun

/-! Two witnesses suffice at a degree with no unique-witness presentation.
Both the domain and the numerical graph may change. -/
namespace TLCA18.Two
open Interaction Index Oracle Witness

variable {U V G : Pred}

theorem widthFinite (w : Width V) : FiniteRows V := by
  intro i
  by_cases h : dom V i
  · obtain ⟨a,x⟩ := h
    by_cases t : ∃ b, V (pair i b) ∧ a ≠ b
    · obtain ⟨b,y,n⟩ := t
      refine ⟨max a b + 1,fun k v => ?_⟩
      by_cases e : a = k
      · omega
      · have := w i a x b y k v n e
        omega
    · exact ⟨a+1,fun k v => Nat.lt_succ_of_le (Nat.le_of_not_gt fun g =>
        t ⟨k,v,Nat.ne_of_lt g⟩)⟩
  · exact ⟨0,fun j a => (h ⟨j,a⟩).elim⟩

theorem zeroUnique (G : Pred) : UniqueWitnesses (zeroGraph G) := by
  intro i j k x y
  simp [zeroGraph] at x y
  exact x.1.trans y.1.symm

theorem uniqueWidth (h : UniqueWitnesses V) : Width V :=
  fun i _ _ b y k z _ _ => h i b k y z

theorem tagWidth (a : Width U) (b : Width V) : Width (tagged U V) := by
  intro i
  by_cases k : L i = 0
  · simpa [Few,row,tagged,plus,k] using a (R i)
  · simpa [Few,row,tagged,plus,k] using b (R i)

def target := bundle table
def graph := tagged (zeroGraph (jump zero)) (tagged table (zeroGraph table))

theorem presentation : Reduces (jump zero) target ∧ Divergent.Difference second graph ∧
    Reduces graph target ∧ (∀ i, target i ↔ ∃ j, graph (pair i j)) ∧ Width graph := by
  have k : Reduces (jump zero) target := leftJoin _ _
  have l : Reduces table target := (rightJoin _ _).trans (rightJoin _ _)
  have h := uniqueWidth (zeroUnique (jump zero))
  refine ⟨k,tagDifference (zeroDifference (Tagged.easy (jumpStrict (jump zero)).1.1))
    (tagDifference tableCost (zeroDifference tableCost)),tagDecision (zeroDecision k)
      (tagDecision l (zeroDecision l)),?_,tagWidth h (tagWidth tableWidth
        (uniqueWidth (zeroUnique _)))⟩
  change ∀ i, target i ↔ dom graph i
  unfold graph
  rw [tagDomain,tagDomain,zeroDomain,zeroDomain]
  exact fun _ => Iff.rfl

theorem presented : RestrictedProjection Width target := by
  obtain ⟨a,d,g,p,w⟩ := presentation
  have id := adaptive_iff.mpr (Reduces.refl target)
  exact ⟨target,id,id,adaptive_iff.mpr a,graph,d,adaptive_iff.mpr g,p,w⟩

/-- These two reductions serve different purposes. The candidate domain
reads the test domain, and the construction oracle reads the graph. -/
theorem noUnique : ¬ RestrictedProjection UniqueWitnesses target := by
  rintro ⟨G,l,r,_,V,d,g,p,q⟩
  have eq : G = dom V := funext fun i => propext (p i)
  subst G
  have a := adaptive_iff.mp l
  have b := adaptive_iff.mp r
  have u : Reduces (dom table) target := (leftJoin _ _).trans (rightJoin _ _)
  exact excludes d ((adaptive_iff.mp g).trans b) b.2 (u.trans a).2 q

/-- All unique graphs at the original domain fail the cost test.
The least-hit selector is one such graph. -/
theorem selectorFails (a : Reduces V target) (b : ∀ i, target i ↔ ∃ j, V (pair i j))
    (u : UniqueWitnesses V) : ¬ Divergent.Difference second V := by
  have id := adaptive_iff.mpr (Reduces.refl target)
  exact fun d => noUnique ⟨target,id,id,adaptive_iff.mpr presentation.1,
    V,d,adaptive_iff.mpr a,b,u⟩

theorem selectorControl :
    ∃ V, Reduces V target ∧ (∀ i, target i ↔ ∃ j, V (pair i j)) ∧
      (∀ z, V z → graph z) ∧ UniqueWitnesses V ∧ ¬ Divergent.Difference second V := by
  obtain ⟨_,_,a,b,_⟩ := presentation
  obtain ⟨V,h,k,s,u⟩ := firstHit a b
  exact ⟨V,h,k,s,u,selectorFails h k u⟩

/-- Dropping the domain summand loses information. -/
theorem dropDomain : ¬ Reduces (dom table) (plus (jump zero) table) := by
  intro h
  let J := plus (jump zero) table
  have a : Reduces target J := (leftJoin _ _).combine (h.combine (rightJoin _ _))
  have b : Reduces J target :=
    presentation.1.combine ((rightJoin _ _).trans (rightJoin _ _))
  have d : Divergent.Difference second J := by
    obtain ⟨A,D,c,e,f⟩ := Two.tableCost
    obtain ⟨M,N,u,v,w⟩ := Tagged.easy (jumpStrict (jump zero)).1.1
    refine ⟨_,_,u.combine c,v.combine e,fun z => ?_⟩
    by_cases k : L z = 0 <;> simp [J,plus,k,w,f]
  exact noUnique ⟨J,adaptive_iff.mpr a,adaptive_iff.mpr b,adaptive_iff.mpr (leftJoin _ _),
    zeroGraph J,zeroDifference d,adaptive_iff.mpr (zeroDecision (Reduces.refl J)),
    by simp [zeroGraph],zeroUnique J⟩

/-- A positive control at the first jump. -/
theorem firstControl : RestrictedProjection UniqueWitnesses (jump zero) := by
  have id := adaptive_iff.mpr (Reduces.refl (jump zero))
  exact ⟨_,id,id,id,_,zeroDifference (Tagged.easy (jumpStrict (jump zero)).1.1),
    adaptive_iff.mpr (zeroDecision (Reduces.refl _)),by simp [zeroGraph],zeroUnique _⟩

/-- Issue 92 and Q004. The same primitive recursive parameter realizes
the degree on all finite pairs and admits a lower map on closed pairs. -/
theorem twoNotOne :
    ∃ (F : Pred) (x : T → Bool), P x ∧
      Adaptive F (agreementAt x) ∧ Adaptive (agreementAt x) F ∧
      Hits.ClosedMap F (agreementAt x) ∧
      ¬ Adaptive F second ∧ ¬ Adaptive second F ∧
      RestrictedProjection Width F ∧ RestrictedProjection FiniteRows F ∧
      ¬ RestrictedProjection UniqueWitnesses F := by
  obtain ⟨a,d,g,p,w⟩ := presentation
  obtain ⟨x,b,_,l,r,t⟩ := realizeProjection (adaptive_iff.mpr a)
    ⟨graph,d,adaptive_iff.mpr g,p⟩
  have occ : Occurs target := ⟨x,(b.comp P.self.decode).encode.num.computable,l,r⟩
  have n (k : Adaptive target second ∨ Adaptive second target) :=
    noUnique ((comparableUnique k).mp occ)
  have id := adaptive_iff.mpr (Reduces.refl target)
  exact ⟨target,x,b,l,r,t,fun h => n (.inl h),fun h => n (.inr h),presented,
    ⟨target,id,id,adaptive_iff.mpr a,graph,d,adaptive_iff.mpr g,p,widthFinite w⟩,noUnique⟩

end TLCA18.Two
