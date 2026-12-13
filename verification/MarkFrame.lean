import DegreeFrame

/-! The parameter used for the oracle construction contains the identity and the
    finite C025 frames.  The old frame lemmas are stated for `target`; this
    file lifts them to the enlarged parameter without changing the path
    certificate. -/
namespace TLCA18.Degree
open Interaction T Index Ber Complexity

def markSet (m : Bank) (p : T) := p = ident ∨ target m p

abbrev MarkAnswer (m : Bank) := SA (markSet m)
abbrev MarkAgree (m : Bank) := NamedEquiv (MarkAnswer m)

theorem markSet.identity_mem (m : Bank) : markSet m Interaction.ident := Or.inl rfl

theorem markSet.self {m : Bank} {p : T} (h : markSet m p) :
    Reaches (markSet m) p := ⟨p,.refl,h⟩

theorem markSet.returns (m : Bank) : Classification.Returns (markSet m) := by
  intro p q h d
  cases h with
  | inl h =>
      subst p
      have e : q = Interaction.ident :=
        (show Normal Interaction.ident from .lam (.var 0)).rigid d
      exact ⟨_,e ▸ .refl,.inl rfl⟩
  | inr h =>
      obtain ⟨u,e,k⟩ := (TLCA18.Degree.returns m) h d
      exact ⟨u,e,.inr k⟩

/-! A frame is variable-headed.  In particular it cannot reduce to the
    identity, which is the only extra member of `markSet`. -/
theorem frameNoIdent (i j k : Nat) (p q : T) :
    ¬ Reaches (fun t : T => t = ident) (Levels.frame i j k p q) := by
  rintro ⟨u,d,rfl⟩
  have n : Neutral (Levels.frame i j k p q) := by
    exact .app (.app (.app (.app (.var _))))
  exact n.noLam ⟨_,d⟩

theorem frameMark (m : Bank) (i j k : Nat) (p q : T) :
    MarkAnswer m (loop ⬝ Levels.frame i j k p q) ↔ D m p q := by
  constructor
  · rintro ⟨u,d,a⟩
    obtain ⟨v,w,rfl,e,f⟩ := d.app_inv loop_root.noLam
    have nv : ¬ CanLam v := fun c => loop_root.noLam (CanLam.back e c)
    cases a with
    | root h =>
        exact (root_iff.mp h ⟨_,.refl,nv⟩).elim
    | app h x =>
        have y : markSet m w := x
        cases y with
        | inl y =>
            subst w
            exact (frameNoIdent i j k p q ⟨_,f,rfl⟩).elim
        | inr y =>
            exact (hit (m := m) (i := i) (j := j) (k := k) (p := p) (q := q)).mp
              ⟨_,f,y⟩
  · intro h
    obtain ⟨u,d,a⟩ := (hit (m := m) (i := i) (j := j) (k := k) (p := p) (q := q)).mpr h
    have aw : markSet m _ := Or.inr a
    exact ⟨_,(Red.app (show Red loop loop from .refl) d),
      Active.app (Active.root loop_root) aw⟩

theorem Link.passMark {m : Bank} {i j : Nat} {p q : T}
    (l : Link m i j p q) (h : markSet m p) : Reaches (markSet m) q := by
  cases h with
  | inl h =>
      subst p
      have e : q = Interaction.ident :=
        l.rigid (show Normal Interaction.ident from .lam (.var 0))
      exact ⟨_,e ▸ .refl,.inl rfl⟩
  | inr h =>
      obtain ⟨u,d,k⟩ := l.pass h
      exact ⟨u,d,.inr k⟩

theorem markConnected {m : Bank} {p q : T} (h : MarkAgree m p q) : D m p q := by
  have y := (named_equiv (.active (markSet m))).mp h
  let tag := T.var 0 ⬝ T.var 0 ⬝ clock 0 ⬝ p
  have r := y (Context.right loop (.right tag .hole))
  change MarkAnswer m (loop ⬝ (tag ⬝ p.ren id)) ↔
    MarkAnswer m (loop ⬝ (tag ⬝ q.ren id)) at r
  rw [ren_id,ren_id,show tag ⬝ p = Levels.frame 0 0 0 p p by rfl,
    show tag ⬝ q = Levels.frame 0 0 0 p q by rfl] at r
  exact (frameMark m 0 0 0 p q).mp (r.mp ((frameMark m 0 0 0 p p).mpr (D.refl p)))

end TLCA18.Degree
