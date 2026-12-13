import DivergentClosure

/-! Run to the first visit to a substituted input, or transfer the
argument list without any such visit. -/
namespace TLCA18.Divergent
open Interaction T

variable {p q M N : T} {X : T → Prop}

theorem Related.can (a : Tests X M N) (h : Related M N p q) (e : CanLam p) : CanLam q := by
  obtain ⟨_,d⟩ := e
  obtain ⟨_,j,_⟩ := d.head_lam
  rcases h.run a j with w|⟨_,k,g⟩
  · exact (w.1 ⟨_,j.red⟩).elim
  cases g.view a with
  | done r => exact (r.1 ⟨_,.refl⟩).elim
  | lam => exact ⟨_,k.red⟩

theorem Related.top (a : Tests X M N) (h : Related M N p q) (e : Top p) :
    Top q ∨ (SA X p ↔ SA X q) := by
  obtain ⟨u,j,d⟩ := Ber.topHead.mp e
  rcases h.run a j with w|⟨v,k,g⟩
  · exact .inr w.2.2
  cases g.view a with
  | done r => exact .inr ((sa_head j).trans (r.2.2.trans (sa_head k).symm))
  | var | lam => exact .inl ⟨_,k.red,trivial⟩
  | app f _ => exact .inl ⟨_,k.red,fun c => d (f.symm.can a.symm c)⟩

theorem Related.active (a : Tests X M N) (h : Related M N p q) : SA X p → SA X q := by
  intro b
  obtain ⟨l,d,r⟩ := floor_iff.mp b
  clear b
  induction d generalizing q with
  | root w =>
    by_cases z : Top q
    · exact ((h.symm.top a.symm z).resolve_left (root_iff.mp w)).mpr ⟨_,.refl,.root w⟩
    · exact ⟨_,.refl,.root (root_iff.mpr z)⟩
  | push j f ih =>
    have b := (floor_iff (X := X)).mpr ⟨_,.push j f,r⟩
    rcases h.run a j with w|⟨_,k,g⟩
    · exact w.2.2.mp b
    apply (sa_head k).mpr
    cases g.view a with
    | done w => exact w.2.2.mp ((sa_head j).mp b)
    | app x y =>
      simp only [List.forall_mem_cons] at r
      obtain ⟨_,e,w⟩ := ih x r.2
      obtain ⟨_,s,z⟩ := (y.keep a.probe).direct.mp r.1
      exact ⟨_,e.app s,.app w z⟩

theorem characterization (m : ¬ Weak M) (n : ¬ Weak N) :
    NamedEquiv (SA X) M N ↔ Probe X M N ∧ Profile X M N := by
  refine ⟨necessary,fun ⟨h,g⟩ => (named_equiv (.active X)).mpr ?_⟩
  have a : Tests X M N := ⟨m,n,h,g⟩
  intro C
  have scope : Scope 0 id := fun D => ⟨D,fun _ => rfl⟩
  have env : Env 0 T.var := fun _ _ => rfl
  have r : Related M N (C.fill M id) (C.fill N id) := by
    simpa only [sub_id] using Related.focus (M := M) (N := N) C scope env env Related.var
  exact ⟨r.active a,r.symm.active a.symm⟩

/-- Two entries in the difference hierarchy. The second cancels the
first only when the two lists both exist and pass the same substitutions. -/
def Live (X : T → Prop) (p : T) := ∃ s, SA X (p.sub s)

def Cancel (X : T → Prop) (p q : T) :=
  ∃ l r, Floor p l ∧ Floor q r ∧ ∀ s, passes X l s ↔ passes X r s

theorem cancelIff (m : ¬ Weak M) (n : ¬ Weak N) (h : Live X M ∨ Live X N) :
    Profile X M N ↔ Cancel X M N := by
  constructor
  · intro a
    obtain ⟨s,x,y⟩ : ∃ s, SA X (M.sub s) ∧ SA X (N.sub s) := by
      rcases h with ⟨s,w⟩|⟨s,w⟩
      · exact ⟨s,w,(a s).mp w⟩
      · exact ⟨s,(a s).mpr w,w⟩
    obtain ⟨l,d,_⟩ := (onSomeList m s).mp x
    obtain ⟨r,e,_⟩ := (onSomeList n s).mp y
    exact ⟨l,r,d,e,fun z => (onList d z).symm.trans ((a z).trans (onList e z))⟩
  · rintro ⟨l,r,d,e,g⟩ s
    exact (onList d s).trans ((g s).trans (onList e s).symm)

def Restricted (X : T → Prop) (p q : T) := ¬ Weak p ∧ ¬ Weak q ∧ ¬ NamedEquiv (SA X) p q

def Enter (X : T → Prop) (p q : T) :=
  ¬ Weak p ∧ ¬ Weak q ∧ (¬ Probe X p q ∨ Live X p ∨ Live X q)

def Leave (X : T → Prop) (p q : T) := Probe X p q ∧ Cancel X p q

theorem difference : Restricted X M N ↔ Enter X M N ∧ ¬ Leave X M N := by
  unfold Restricted Enter Leave
  by_cases m : Weak M
  · simp [m]
  by_cases n : Weak N
  · simp [n]
  rw [characterization m n]
  by_cases h : Live X M ∨ Live X N
  · rw [cancelIff m n h]
    simp only [m,n,h]
    grind
  have d : Profile X M N := fun s =>
    ⟨fun k => (h (.inl ⟨s,k⟩)).elim,fun k => (h (.inr ⟨s,k⟩)).elim⟩
  simp only [d,m,n,h]
  grind

end TLCA18.Divergent
