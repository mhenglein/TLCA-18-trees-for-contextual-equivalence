import Classification

namespace TLCA18.Index
open Interaction T Classification

/-! A finite edit of closed payloads can be reified as one open function.
    The swap exchanges the new binder with the edit's bound variable. -/

private def swap01 : Nat → Nat
  | 0 => 1
  | 1 => 0
  | i+2 => i+2

private theorem swap01_ren_inst (t a : T) (ha : a.Closed) :
    (lam (t.ren swap01)).inst a = lam (t.inst a) := by
  unfold T.inst
  rw [T.sub_lam, T.sub_ren]
  have eq : (fun i => up (ext a T.var) (swap01 i)) = ext a T.var := by
    funext i
    cases i with
    | zero => simp [swap01, up, ext, ha.ren]
    | succ i =>
      cases i with
      | zero => simp [swap01, up, ext]
      | succ i => simp [swap01, up, ext]
  rw [eq]

private theorem edit_body {A B p q : T} (a : A.Closed) (b : B.Closed)
    (h : Edit A B p q) : ∃ t : T, Red (t.inst A) p ∧ t.inst B = q := by
  induction h with
  | var i =>
      refine ⟨T.var (i + 1), ?_, ?_⟩
      · change Red (ext A T.var (i+1)) (T.var i)
        rw [ext_succ]
        exact .refl
      · change ext B T.var (i+1) = T.var i
        rw [ext_succ]
  | lam h ih =>
      obtain ⟨t, r, e⟩ := ih
      refine ⟨lam (t.ren swap01), ?_, ?_⟩
      · rw [swap01_ren_inst _ _ a]
        exact r.lam
      · rw [swap01_ren_inst _ _ b, e]
  | app h₁ h₂ ih₁ ih₂ =>
      obtain ⟨t, r, e⟩ := ih₁
      obtain ⟨u, s, f⟩ := ih₂
      refine ⟨t ⬝ u, ?_, ?_⟩
      · change Red (t.inst A ⬝ u.inst A) _
        exact r.app s
      · change t.inst B ⬝ u.inst B = _
        rw [e, f]
  | replace h =>
      refine ⟨T.var 0, ?_, ?_⟩
      · exact h
      · rfl

private theorem edit_application {A B p q : T} (a : A.Closed) (b : B.Closed)
    (h : Edit A B p q) :
    ∃ t : T, Red (t ⬝ A) p ∧ Red (t ⬝ B) q := by
  obtain ⟨t, r, e⟩ := edit_body a b h
  refine ⟨lam t, (Red.beta t A).trans r, ?_⟩
  simpa only [e] using (Red.beta t B)

private theorem applications_of_separates (X : T → Prop) (st : Returns X)
    (d : Separates X) :
    ∀ A B : T, A.Closed → B.Closed →
      (A ≋ B) ∨
        (∃ t : T, Reaches X (t ⬝ A) ∧ ¬ Reaches X (t ⬝ B)) ∨
        (∃ t : T, Reaches X (t ⬝ B) ∧ ¬ Reaches X (t ⬝ A)) := by
  intro A B a b
  by_cases e : A ≋ B
  · exact .inl e
  · rcases d a b e with ⟨p, q, xp, edit, miss⟩ | ⟨p, q, xp, edit, miss⟩
    · obtain ⟨t, r, bRed⟩ := edit_application a b edit
      exact .inr (.inl ⟨t, ⟨p, r, xp⟩, fun hq => miss (st.forward bRed hq)⟩)
    · obtain ⟨t, r, bRed⟩ := edit_application b a edit
      exact .inr (.inr ⟨t, ⟨p, r, xp⟩, fun hq => miss (st.forward bRed hq)⟩)

theorem applications (X : T → Prop) :
    Recovers X ↔ Returns X ∧ ∀ A B : T, A.Closed → B.Closed →
      (A ≋ B) ∨
        (∃ t : T, Reaches X (t ⬝ A) ∧ ¬ Reaches X (t ⬝ B)) ∨
        (∃ t : T, Reaches X (t ⬝ B) ∧ ¬ Reaches X (t ⬝ A)) := by
  constructor
  · intro h
    exact ⟨h.returns, applications_of_separates X h.returns h.separates⟩
  · rintro ⟨s, app⟩
    apply (direct_iff X).mp
    intro M N
    constructor
    · intro h
      let n := max (width M) (width N)
      have m : M.Scoped n := scope_width (Nat.le_max_left _ _)
      have k : N.Scoped n := scope_width (Nat.le_max_right _ _)
      have am : (pad n M).Closed := Universal.padScope (by simpa using m)
      have bn : (pad n N).Closed := Universal.padScope (by simpa using k)
      have move : Below (Reaches X) M N :=
        (named_order (M := M) (N := N) (P := Reaches X)
          (fun e => s.iff e.red)).mp (fun C => (h C).mp)
      have moveBack : Below (Reaches X) N M :=
        (named_order (M := N) (N := M) (P := Reaches X)
          (fun e => s.iff e.red)).mp (fun C => (h C).mpr)
      have eq : pad n M ≋ pad n N := by
        apply Classical.byContradiction
        intro ne
        rcases app (pad n M) (pad n N) am bn with same | ⟨t, left, right⟩ | ⟨t, left, right⟩
        · exact ne same
        · have moved := move (Context.right t (wrap n)) (by
            simpa only [Context.fill, wrap_eq m] using left)
          exact right (by
            simpa only [Context.fill, wrap_eq k] using moved)
        · have moved := moveBack (Context.right t (wrap n)) (by
            simpa only [Context.fill, wrap_eq k] using left)
          exact right (by
            simpa only [Context.fill, wrap_eq m] using moved)
      exact Universal.unpadJoin eq
    · intro eq
      have moveMN : Below (Reaches X) M N := by
        intro C hC
        obtain ⟨z, rM, rN⟩ := eq
        exact (s.iff (C.red id rN)).mpr ((s.iff (C.red id rM)).mp hC)
      have moveNM : Below (Reaches X) N M := by
        intro C hC
        obtain ⟨z, rM, rN⟩ := eq
        exact (s.iff (C.red id rM)).mpr ((s.iff (C.red id rN)).mp hC)
      intro C
      exact ⟨(named_order (M := M) (N := N) (P := Reaches X)
          (fun e => s.iff e.red)).mpr moveMN C,
        (named_order (M := N) (N := M) (P := Reaches X)
          (fun e => s.iff e.red)).mpr moveNM C⟩

end TLCA18.Index
