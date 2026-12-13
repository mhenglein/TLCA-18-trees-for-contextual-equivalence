import Universal
import Finite

/-!
Characterize the parameters of relative strong activity giving precisely beta
conversion. The criterion only uses syntax, beta reduction and membership in X.
-/
namespace TLCA18.Classification
open Interaction T Universal

/-- Each reduct of a member has a path back into the set. -/
def Returns (X : T → Prop) : Prop :=
  ∀ {p q}, X p → Red p q → Reaches X q

/-- Replace disjoint occurrences of reducts of A by copies of B.
    We use this relation with A and B closed. The surrounding terms can be open. -/
inductive Edit (A B : T) : T → T → Prop
  | var (i) : Edit A B (.var i) (.var i)
  | lam {p q} : Edit A B p q → Edit A B (.lam p) (.lam q)
  | app {p q u v : T} : Edit A B p q → Edit A B u v → Edit A B (p ⬝ u) (q ⬝ v)
  | replace {p} : Red A p → Edit A B p B

def Escapes (X : T → Prop) (A B : T) : Prop :=
  ∃ p q, X p ∧ Edit A B p q ∧ ¬ Reaches X q

def Separates (X : T → Prop) : Prop :=
  ∀ {A B : T}, A.Closed → B.Closed → ¬ (A ≋ B) → Escapes X A B ∨ Escapes X B A

def Recovers (X : T → Prop) : Prop :=
  ∀ M N, NamedEquiv (SA X) M N ↔ M ≋ N

def Direct (X : T → Prop) : Prop :=
  ∀ M N, NamedEquiv (Reaches X) M N ↔ M ≋ N

variable {M N A B p q u v : T} {X : T → Prop}

theorem Returns.forward (s : Returns X) (r : Red p q) (h : Reaches X p) : Reaches X q := by
  obtain ⟨_,d,x⟩ := h
  obtain ⟨_,e,k⟩ := r.join d
  obtain ⟨_,f,y⟩ := s x k
  exact ⟨_,e.trans f,y⟩

theorem Returns.stable (s : Returns X) : Stable X :=
  (saturation X).mpr (fun r h => s.forward r h)

theorem Returns.iff (s : Returns X) (r : Red p q) : Reaches X p ↔ Reaches X q :=
  ⟨s.forward r, fun ⟨_,d,x⟩ => ⟨_,r.trans d,x⟩⟩

theorem Recovers.returns (h : Recovers X) : Returns X := by
  intro p q x r
  have e := (h p q).mpr r.eqv (.right loop .hole)
  simp only [Context.named,ren_id,channel] at e
  exact e.mp ⟨_,.refl,x⟩

/-! Each edit gives a finite program. All its uses close the input in the
    same way, even under extra binders. The selected reducts may be different. -/

theorem Edit.refl (p : T) : Edit A B p p := by
  induction p with
  | var => exact .var _
  | lam _ ih => exact .lam ih
  | app _ _ l r => exact .app l r

theorem Edit.program {n} (m : M.Scoped n) (k : N.Scoped n)
    (h : Edit (pad n M) (pad n N) p q) :
    ∃ c : Code, ∀ σ, Red (c.read M σ) p ∧ c.read N σ = q := by
  induction h with
  | var i => exact ⟨.idx i,fun _ => ⟨.refl,rfl⟩⟩
  | lam _ ih =>
    obtain ⟨c,f⟩ := ih
    exact ⟨.bind 0 c,fun σ => ⟨(f (enter 0 σ)).1.lam,congrArg T.lam (f (enter 0 σ)).2⟩⟩
  | app _ _ l r =>
    obtain ⟨c,f⟩ := l
    obtain ⟨d,g⟩ := r
    exact ⟨.ap c d,fun σ => ⟨(f σ).1.app (g σ).1,by rw [Code.read,(f σ).2,(g σ).2]⟩⟩
  | replace r =>
    refine ⟨(wrap n).code,fun σ => ?_⟩
    rw [Context.read,Context.read,wrap_eq m,wrap_eq k]
    exact ⟨r,rfl⟩

theorem noEscape {n} (m : M.Scoped n) (k : N.Scoped n)
    (h : Below (Reaches X) M N) : ¬ Escapes X (pad n M) (pad n N) := by
  rintro ⟨p,q,x,e,miss⟩
  obtain ⟨c,f⟩ := e.program m k
  apply miss
  rw [← (f id).2]
  exact h.many c id id (fun C => ⟨C,fun _ => rfl⟩) ⟨_,(f id).1,x⟩

theorem criterion_direct (s : Returns X) (d : Separates X) : Direct X := by
  intro M N
  have stable : ∀ {p q}, Hs p q → (Reaches X p ↔ Reaches X q) := fun r => s.iff r.red
  constructor
  · intro h
    let n := max (width M) (width N)
    have m : M.Scoped n := scope_width (Nat.le_max_left _ _)
    have k : N.Scoped n := scope_width (Nat.le_max_right _ _)
    have a : (pad n M).Closed := padScope (by simpa using m)
    have b : (pad n N).Closed := padScope (by simpa using k)
    apply unpadJoin (n := n)
    apply Classical.byContradiction
    intro bad
    exact (d a b bad).elim
      (noEscape m k ((named_order stable).mp fun C => (h C).mp))
      (noEscape k m ((named_order stable).mp fun C => (h C).mpr))
  · rintro ⟨_,r,t⟩ C
    rw [← Context.indices_eq,← Context.indices_eq]
    exact (s.iff (Context.red _ _ r)).trans (s.iff (Context.red _ _ t)).symm

theorem Direct.recovers (h : Direct X) : Recovers X := by
  have s : Returns X := by
    intro p q x r
    have e := (h p q).mpr r.eqv .hole
    simp only [Context.named,ren_id] at e
    exact e.mp ⟨_,.refl,x⟩
  intro M N
  constructor
  · intro e
    apply (h M N).mp
    intro C
    simpa only [Context.named,ren_id,channel] using e (.right loop C)
  · exact fun r => (Interaction.main (.active X) M N).mpr (stableEq s.stable r)

/-! Necessity. In each marked pair, the outer Ω prevents an internal
    reduction from interacting with the surrounding syntax. The two closed
    payloads can reduce independently. -/

abbrev Trace (A B : T) := Simulation.Link A.Closed B.Closed (Red A) (Red B)

theorem reductsSafe (A : T) : Simulation.Safe A.Closed (Red A) :=
  ⟨fun a {_} d => d.closed a,fun d r => d.trans r.red⟩

theorem Trace.mark (a : A.Closed) (b : B.Closed) (d : Red A u) (e : Red B v) :
    Trace A B (loop ⬝ u) (loop ⬝ v) := Simulation.Link.mark a b d e

theorem Trace.refl (p : T) : Trace A B p p :=
  Simulation.Link.refl p

theorem Trace.symm (h : Trace A B p q) : Trace B A q p :=
  Simulation.Link.symm h

theorem Trace.ren (h : Trace A B p q) (f) : Trace A B (p.ren f) (q.ren f) :=
  Simulation.Link.ren (reductsSafe _) (reductsSafe _) h f

theorem Trace.sub (h : Trace A B p q) {s r : Nat → T} (e : ∀ i, Trace A B (s i) (r i)) :
    Trace A B (p.sub s) (q.sub r) :=
  Simulation.Link.sub (reductsSafe _) (reductsSafe _) h e

theorem Trace.fill (h : Trace A B p q) (C : Context) (σ) :
    Trace A B (C.fill p σ) (C.fill q σ) :=
  Simulation.Link.fill (reductsSafe _) (reductsSafe _) h C σ

theorem Trace.step (h : Trace A B p q) (r : Par p u) : ∃ v, Par q v ∧ Trace A B u v :=
  Simulation.Link.step (reductsSafe _) (reductsSafe _) h r

theorem Trace.red (h : Trace A B p q) (r : Red p u) : ∃ v, Red q v ∧ Trace A B u v :=
  Simulation.Link.red (reductsSafe _) (reductsSafe _) h r

theorem Trace.root (h : Trace A B p q) (d : Root p) : Root q :=
  Simulation.Link.root (reductsSafe _) (reductsSafe _) h d

/-- Replace each marked payload by the very same B, then reduce each
    copy to the particular reduct required on the right. -/
theorem Trace.edit (h : Trace A B p q) : ∃ t, Edit A B p t ∧ Red t q := by
  induction h with
  | var => exact ⟨_,.var _,.refl⟩
  | lam _ ih =>
    obtain ⟨_,e,r⟩ := ih
    exact ⟨_,.lam e,r.lam⟩
  | app _ _ l r =>
    obtain ⟨_,e,k⟩ := l
    obtain ⟨_,f,d⟩ := r
    exact ⟨_,.app e f,k.app d⟩
  | mark _ _ r t => exact ⟨_,.app (.refl loop) (.replace r),t.right loop⟩

theorem keep (s : Returns X) (d : ¬ Escapes X A B) (x : X p) (e : Edit A B p u)
    (r : Red u q) : Reaches X q :=
  s.forward r (Classical.byContradiction fun k => d ⟨_,_,x,e,k⟩)

/-- If the whole application is a mark, its payload is the final argument.
    Otherwise project every mark inside the final argument at once. -/
theorem Trace.active (s : Returns X) (d : ¬ Escapes X A B)
    (h : Trace A B p q) (a : Active X p) : SA X q := by
  induction a generalizing q with
  | root k => exact ⟨_,.refl,.root (h.root k)⟩
  | app _ x ih =>
    cases h with
    | app l r =>
      obtain ⟨_,e,g⟩ := Trace.edit r
      obtain ⟨_,k,t⟩ := keep s d x e g
      obtain ⟨_,f,w⟩ := ih l
      exact ⟨_,f.app k,.app w t⟩
    | mark _ _ r t => exact channel.mpr (keep s d x (.replace r) t)

theorem Trace.move (s : Returns X) (d : ¬ Escapes X A B)
    (h : Trace A B p q) : SA X p → SA X q := by
  rintro ⟨_,r,a⟩
  obtain ⟨_,e,g⟩ := h.red r
  obtain ⟨_,t,k⟩ := g.active s d a
  exact ⟨_,e.trans t,k⟩

theorem collision (s : Returns X) (a : A.Closed) (b : B.Closed)
    (d : ¬ Escapes X A B) (e : ¬ Escapes X B A) :
    NamedEquiv (SA X) (loop ⬝ A) (loop ⬝ B) := by
  apply (named_equiv (.active X)).mpr
  intro C
  have h := (Trace.mark a b .refl .refl).fill C id
  exact ⟨h.move s d,h.symm.move s e⟩

theorem unloop (r : loop ⬝ A ≋ loop ⬝ B) : A ≋ B := by
  obtain ⟨_,d,t⟩ := r
  obtain ⟨_,rfl,e⟩ := Simulation.unguard d
  obtain ⟨_,g,k⟩ := Simulation.unguard t
  cases g
  exact ⟨_,e,k⟩

theorem Recovers.separates (h : Recovers X) : Separates X := by
  intro A B a b ne
  apply Classical.byContradiction
  intro bad
  have e := collision h.returns a b (fun x => bad (.inl x)) (fun x => bad (.inr x))
  exact ne (unloop ((h _ _).mp e))

/-- The classification for ordinary contexts, without a closed-input restriction. -/
theorem classify (X : T → Prop) : Recovers X ↔ Returns X ∧ Separates X :=
  ⟨fun h => ⟨h.returns,h.separates⟩,fun ⟨s,d⟩ => (criterion_direct s d).recovers⟩

theorem classifyTrees (X : T → Prop) :
    (∀ M N, response (.active X) M = response (.active X) N ↔ M ≋ N) ↔
      Returns X ∧ Separates X := by
  simp only [← Interaction.main,Mode.obs]
  exact classify X

/-- The global recovery questions coincide. No pointwise equivalence is asserted. -/
theorem direct_iff (X : T → Prop) : Direct X ↔ Recovers X :=
  ⟨Direct.recovers,fun h => criterion_direct h.returns h.separates⟩

end TLCA18.Classification
