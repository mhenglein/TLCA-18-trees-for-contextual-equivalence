import ActiveBound

/-! A single witness handles arbitrary enumerable relative parameters.
Use the literal argument test at the chosen reduct. No return assumption. -/
namespace TLCA18.Ber
open Interaction T Index

abbrev Test := T → Nat → Bool
def Enumerable (X : T → Prop) :=
  ∃ f : Test, P (fun z : T × Nat => f z.1 z.2) ∧ ∀ p, X p ↔ ∃ n, f p n = true

abbrev Args := List (T × Nat)
def spineOf (t : T) (l : Args) := l.foldr (fun a r => r ⬝ a.1) t
def passed (f : Test) (l : Args) := l.all fun a => f a.1 a.2

theorem shape {X : T → Prop} {f : Test} (h : ∀ p, X p ↔ ∃ n, f p n = true) (p) :
    Active X p ↔ ∃ u l, Root u ∧ passed f l = true ∧ p = spineOf u l := by
  constructor
  · intro d
    induction d with
    | root a => exact ⟨_,[],a,rfl,rfl⟩
    | app _ y ih =>
      obtain ⟨u,l,a,b,rfl⟩ := ih
      obtain ⟨n,w⟩ := (h _).mp y
      exact ⟨u,(_,n)::l,a,by simp [passed] at b ⊢; exact ⟨w,b⟩,rfl⟩
  · rintro ⟨u,l,a,b,rfl⟩
    induction l with
    | nil => exact .root a
    | cons x l ih =>
      rw [passed,List.all_cons,Bool.and_eq_true] at b
      exact .app (ih b.2) ((h _).mpr ⟨_,b.1⟩)

theorem headShape (p : T) : HeadForm p ↔ ∃ n t, Active AnyArg t ∧ p = pad n t := by
  constructor
  · intro h
    induction h with
    | base a => exact ⟨0,_,a,rfl⟩
    | lam _ ih =>
      obtain ⟨n,_,a,rfl⟩ := ih
      exact ⟨n+1,_,a,rfl⟩
  · rintro ⟨n,t,h,rfl⟩
    induction n with
    | zero => exact .base h
    | succ _ ih => exact .lam ih

theorem padP : P (fun z : T × Nat => pad z.2 z.1) := by
  apply P.iter (u := fun t n => pad n t) (s := fun _ _ => lam) P.self _ (fun _ _ => rfl)
  numeric []

theorem topAtP : P (fun z : T × Nat × Nat => topAt z.1 z.2.1 z.2.2) := by
  have h : P redex := by unfold redex; numeric []
  have q : P (fun z : T × Nat × Nat => (read (R z.2.1) : T)) := P.self.snd.fst.rightN.decode
  apply P.conj (q.mem (P.self.fst.waveN P.self.snd.fst.leftN))
  exact ((q.waveN P.self.snd.snd).any (h.comp P.self.snd)).neg

abbrev Certificate := T × Args × Nat × Nat
def target (c : Certificate) := pad c.2.2.1 (spineOf c.1 c.2.1)
def precheck (head : Bool) (f : Test) (p : T) (c : Certificate) :=
  (head || decide (c.2.2.1 = 0)) && passed f c.2.1 &&
    decide (target c ∈ wave p c.2.2.2)
def activityTest (head : Bool) (f : Test) (p : T) (j k l : Nat) :=
  precheck head f p (read j) && !(topAt (read j : Certificate).1 k l)

variable {f : Test} {head : Bool}

theorem activityP (a : P (fun z : T × Nat => f z.1 z.2)) :
    termPR (activityTest head f) := by
  have t : P target := by
    have r : P (fun c : Certificate => spineOf c.1 c.2.1) := by
      apply P.foldList (f := fun _ (a : T × Nat) r => r ⬝ a.1) P.self.snd.fst P.self.fst
      numeric []
    exact padP.comp (r.mk P.self.snd.snd.fst)
  have p : P (fun z : T × Certificate => precheck head f z.1 z.2) := by
    unfold precheck passed
    apply P.conj
    · apply P.conj
      · numeric []
      · exact P.self.snd.snd.fst.all (a.comp P.self.snd)
    · exact (t.comp P.self.snd).mem (P.self.fst.waveN P.self.snd.snd.snd.snd)
  exact (p.comp (P.self.fst.mk P.self.snd.fst.decode)).conj
    (topAtP.comp ((P.self.snd.fst.decode (β := Certificate)).fst.mk P.self.snd.snd)).neg

theorem rootTest (p) : Root p ↔ ∀ k, ∃ l, !(topAt p k l) = true := by
  rw [root_iff,top_iff]
  constructor
  · intro h k
    apply Classical.byContradiction
    intro d
    exact h ⟨k,fun l => by
      cases e : topAt p k l with
      | true => rfl
      | false => exact (d ⟨l,by simp [e]⟩).elim⟩
  · rintro h ⟨k,g⟩
    obtain ⟨l,t⟩ := h k
    simp [g] at t

theorem activity_iff (p) :
    (∃ j, ∀ k, ∃ l, activityTest head f p j k l = true) ↔
      ∃ n u l, (head = true ∨ n = 0) ∧ Root u ∧ passed f l = true ∧
        Red p (pad n (spineOf u l)) := by
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨_,z⟩ := h 0
    have w := (Bool.and_eq_true_iff.mp z).1
    simp only [precheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at w
    refine ⟨_,_,_,w.1.1,(rootTest _).mpr ?_,w.1.2,wave_sound w.2⟩
    intro k
    obtain ⟨l,d⟩ := h k
    exact ⟨l,(Bool.and_eq_true_iff.mp d).2⟩
  · rintro ⟨n,u,l,b,r,v,e⟩
    obtain ⟨m,g⟩ := wave_complete e
    refine ⟨code (u,l,n,m),fun k => ?_⟩
    obtain ⟨t,d⟩ := (rootTest u).mp r k
    refine ⟨t,?_⟩
    simp only [activityTest,Index.recover,precheck,target,Bool.and_eq_true,Bool.or_eq_true,
      decide_eq_true_eq]
    exact ⟨⟨⟨b,v⟩,g⟩,d⟩

variable {a b : Nat → T}

theorem enumerableUpper {X} (d : Enumerable X) (x : P a) (y : P b) :
    Pi₄ (fun n => NamedEquiv (SA X) (a n) (b n)) := by
  obtain ⟨r,h,g⟩ := d
  refine context₄ (.active X) ⟨_,activityP (head := false) h,fun t => ?_⟩ x y
  rw [activity_iff]
  constructor
  · rintro ⟨_,e,v⟩
    obtain ⟨_,_,z,w,rfl⟩ := (shape g _).mp v
    exact ⟨0,_,_,.inr rfl,z,w,e⟩
  · rintro ⟨_,_,_,u,z,w,e⟩
    obtain rfl := u.resolve_left (by decide)
    exact ⟨_,e,(shape g _).mpr ⟨_,_,z,w,rfl⟩⟩

theorem headUpper (x : P a) (y : P b) :
    Pi₄ (fun n => NamedEquiv HA (a n) (b n)) := by
  let r : Test := fun _ _ => true
  have g (p : T) : AnyArg p ↔ ∃ n, r p n = true := ⟨fun _ => ⟨0,rfl⟩,fun _ => trivial⟩
  refine context₄ .head ⟨_,activityP (head := true) (f := r) (P.const true),fun t => ?_⟩ x y
  rw [activity_iff]
  constructor
  · rintro ⟨_,e,v⟩
    obtain ⟨n,_,q,rfl⟩ := (headShape _).mp v
    obtain ⟨_,_,z,w,rfl⟩ := (shape g _).mp q
    exact ⟨n,_,_,.inl rfl,z,w,e⟩
  · rintro ⟨n,_,_,_,z,w,e⟩
    exact ⟨_,e,(headShape _).mpr ⟨n,_,(shape g _).mpr ⟨_,_,z,w,rfl⟩,rfl⟩⟩

def FullComparison (O : T → Prop) :=
  Complete₄ (AtFixed (NamedEquiv O)) ∧ Complete₄ (AtPair (NamedEquiv O))

theorem strongComplete : FullComparison (SA AnyArg) := by
  have d : Enumerable AnyArg := ⟨fun _ _ => true,P.const true,
    fun _ => ⟨fun _ => ⟨0,rfl⟩,fun _ => trivial⟩⟩
  apply compare₄ _ (enumerableUpper d)
  intro S h
  obtain ⟨_,u,w⟩ := simultaneous₄ h
  exact ⟨_,u,fun n => (w n).2.1⟩

theorem headComplete : FullComparison HA := by
  apply compare₄ _ headUpper
  intro S h
  obtain ⟨_,u,w⟩ := simultaneous₄ h
  exact ⟨_,u,fun n => (w n).2.2.1⟩

theorem normalComplete {X} (d : Enumerable X) (i : X ident) (t : ∀ p, X p → Normal p) :
    FullComparison (SA X) := by
  apply compare₄ _ (enumerableUpper d)
  intro S h
  obtain ⟨_,u,w⟩ := simultaneous₄ h
  exact ⟨_,u,fun n => (w n).2.2.2 X i t⟩

theorem identityComplete : FullComparison (SA (fun p => p = ident)) := by
  refine normalComplete (X := fun p => p = ident) ?_ rfl ?_
  · exact ⟨fun p _ => decide (p = ident),P.self.fst.test (P.const ident),by simp⟩
  · rintro _ rfl; exact .lam (.var 0)

end TLCA18.Ber
