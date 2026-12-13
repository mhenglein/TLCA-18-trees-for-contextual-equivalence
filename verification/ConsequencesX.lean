import Classification

/-! Controls for the two conditions and a necessary shape of recovering sets. -/
namespace TLCA18.Classification
open Interaction T Universal

variable {M N A B p q u v : T} {X : T → Prop}

theorem pairClosed (a : A.Closed) (b : B.Closed) : (pair A B).Closed :=
  ⟨⟨Nat.zero_lt_succ _,a.scoped 1⟩,b.scoped 1⟩

theorem identityFirst : ¬ (ident ≋ first) := by
  rintro ⟨_,r,t⟩
  have a : Normal ident := .lam (.var _)
  have b : Normal first := .lam (.lam (.var _))
  cases (a.rigid r).symm.trans (b.rigid t)

theorem twinCriteria : Returns twins ∧ Separates twins := by
  apply (classifyTrees twins).mp
  exact fun _ _ => twinTrees

theorem allCriteria : Returns AnyArg ∧ ¬ Separates AnyArg := by
  have no {a b} : ¬ Escapes AnyArg a b :=
    fun ⟨_,_,_,_,miss⟩ => miss ⟨_,.refl,trivial⟩
  exact ⟨fun _ _ => ⟨_,.refl,trivial⟩,fun h =>
    (h (Mode.probes .weak).1 (show first.Closed from by change 1 < 2; decide) identityFirst).elim no no⟩

theorem frozenRead (r : Reaches exactSet (pair (freeze A) B)) : Red B A := by
  obtain ⟨_,t,x⟩ := r
  obtain ⟨_,_,rfl⟩ := shape _ x
  obtain ⟨_,_,e,d,g⟩ := unpair t
  cases e
  exact inject ((rigid _).rigid d) ▸ g

theorem frozenCriteria : ¬ Returns exactSet ∧ Separates exactSet := by
  constructor
  · intro s
    have c := (Mode.probes .weak).1
    have r := frozenRead (s (hit freeze (c.app c)) (pairRed .refl redex_parameter.1))
    have n : Normal ident := .lam (.var _)
    cases n.rigid r
  · intro A B a _ ne
    exact .inl ⟨_,_,hit freeze a,.lam (.app (.refl _) (.replace .refl)),
      fun h => ne (frozenRead h).eqv.symm⟩

/-- Literal syntax inside a term, including below any number of binders. -/
inductive Inside (a : T) : T → Prop
  | here : Inside a a
  | lam {p : T} : Inside a p → Inside a (.lam p)
  | left {p q : T} : Inside a p → Inside a (p ⬝ q)
  | right {p q : T} : Inside a q → Inside a (p ⬝ q)

theorem Inside.normal (h : Inside A p) (n : Normal p) : Normal A := by
  induction h with
  | here => exact n
  | lam _ ih => cases n with | lam a => exact ih a
  | left _ ih => cases n with | app _ a _ => exact ih a
  | right _ ih => cases n with | app _ _ b => exact ih b

/-- An edit between guarded terms produces precisely the marks needed
    for the simulation, even if the selected occurrences are reducts. -/
theorem guarded (a : A.Closed) (b : B.Closed)
    (h : Edit (loop ⬝ A) (loop ⬝ B) p q) : Trace A B p q := by
  induction h with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r
  | replace d =>
    obtain ⟨_,rfl,t⟩ := Simulation.unguard d
    exact .mark a b t .refl

theorem surviving (h : Trace (pair A M) B p q) (ne : p ≠ q) :
    ∃ a, Red A a ∧ Inside a p := by
  induction h with
  | var => exact (ne rfl).elim
  | lam _ ih =>
    obtain ⟨_,r,d⟩ := ih (fun e => ne (congrArg T.lam e))
    exact ⟨_,r,.lam d⟩
  | @app p q u v _ _ l r =>
    by_cases e : p = q
    · obtain ⟨_,k,d⟩ := r (fun f => ne (by rw [e,f]))
      exact ⟨_,k,.right d⟩
    · obtain ⟨_,k,d⟩ := l e
      exact ⟨_,k,.left d⟩
  | mark _ _ t _ =>
    obtain ⟨_,_,rfl,k,_⟩ := unpair t
    exact ⟨_,k,.right (.lam (.left (.right .here)))⟩

def Persistent (X : T → Prop) (A : T) : Prop :=
  ∃ x, X x ∧ ∀ p, Red x p → ∃ a, Red A a ∧ Inside a p

theorem persistentOfEscape (s : Returns X) (a : (pair A M).Closed) (b : B.Closed)
    (d : Escapes X (loop ⬝ pair A M) (loop ⬝ B)) : Persistent X A := by
  obtain ⟨x,y,m,e,f⟩ := d
  refine ⟨x,m,fun p r => ?_⟩
  obtain ⟨_,t,h⟩ := (guarded a b e).red r
  apply surviving h
  rintro rfl
  obtain ⟨_,g,w⟩ := s m r
  exact f ⟨_,t.trans g,w⟩

/-- For each closed A some x in X retains a reduct of A inside *every*
    reduct of x. Neither location nor reduct of A has to stay fixed. -/
theorem Recovers.persistent (h : Recovers X) (a : A.Closed) : Persistent X A := by
  have i := pairClosed a (Mode.probes .weak).1
  have k := pairClosed a (show first.Closed from by change 1 < 2; decide)
  have ne : ¬ (loop ⬝ pair A ident ≋ loop ⬝ pair A first) := by
    intro g
    obtain ⟨_,d,e⟩ := unloop g
    obtain ⟨_,_,rfl,_,m⟩ := unpair d
    obtain ⟨_,_,f,_,n⟩ := unpair e
    cases f
    exact identityFirst ⟨_,m,n⟩
  exact (h.separates (loop_closed.app i) (loop_closed.app k) ne).elim
    (persistentOfEscape h.returns i k) (persistentOfEscape h.returns k i)

theorem Inside.size (h : Inside A p) : Finite.nodes A ≤ Finite.nodes p := by
  induction h <;> simp [Finite.nodes] <;> omega

/-- One witness for both conclusions, uniformly over all its reducts. -/
theorem Recovers.large (h : Recovers X) (n : Nat) :
    ∃ x, X x ∧ ∀ q, Red x q → ¬ Normal q ∧ n < Finite.nodes q := by
  obtain ⟨x,k,g⟩ := h.persistent (Finite.tagClosed n)
  refine ⟨x,k,fun q r => ?_⟩
  obtain ⟨_,t,d⟩ := g _ r
  rw [Finite.fixedRed t] at d
  have z := d.size
  rw [Finite.tag,Finite.nodes,Finite.big] at z
  exact ⟨fun norm => (loop_stack [Finite.payload n]).noWeak ⟨_,.refl,(d.normal norm).weak⟩,by omega⟩

theorem boundedFailure {n} (bound : Finite.Bounded n X) : ¬ Recovers X := by
  intro h
  obtain ⟨_,x,g⟩ := h.large n
  exact (bound _ x).elim (g _ .refl).1 (Nat.not_le.mpr (g _ .refl).2)

theorem nonnormalizing (h : Recovers X) : ∃ p, X p ∧ ¬ Reaches Normal p := by
  obtain ⟨p,x,g⟩ := h.large 0
  exact ⟨p,x,fun ⟨q,r,n⟩ => (g q r).1 n⟩

end TLCA18.Classification
