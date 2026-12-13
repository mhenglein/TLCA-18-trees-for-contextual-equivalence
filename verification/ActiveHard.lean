import ActiveSync
import BerHard

/-! One program works for all three activity modes. It also works
for every set of normal forms containing the identity. -/
namespace TLCA18.Ber
open Interaction T Index Realizer Coding

def projects (X : T → Prop) (mode : Mode) :=
  (∀ {t}, ¬ CanLam t → (mode.obs t ↔ SA X t)) ∧
  (∀ {p q}, Sync (SA X) p q → mode.obs p → mode.obs q)

theorem relative {X} (h : Preserved X) : projects X (.active X) :=
  ⟨fun _ => Iff.rfl,fun d => d.active h⟩

theorem heads : projects AnyArg .head := ⟨ha_of_noLam,fun d => d.head⟩

theorem seriesEq {f g s : T} {F : Matrix₄} (a : f.Closed) (b : g.Closed) (c : s.Closed)
    (u : holds Nat.succ s)
    (m : holds (fun e i => down (depth (F e i))) f)
    (r : holds (fun e i => rise (depth (F e i))) g) (e)
    {X : T → Prop} {mode : Mode} (x : X ident) (z : projects X mode) :
    NamedEquiv mode.obs (series f g s e) reference ↔ accepts F e := by
  have j := churchClosed e
  have cl := startClosed (a.app j) (b.app j) c
  have k := streamTape cl c u
  have fixed := constantTape fixedClosed
  have dark : ¬ CanLam fixedRow := app_not_lam loop_root.noLam
  have ok : SA X fixedRow := ⟨_,.refl,.app (.root loop_root) x⟩
  have rows (i) := activeRow a b c u m r e i
  have closed (i) := cl.app (ticks c u i).1
  rw [named_equiv mode]
  constructor
  · intro eq i
    have seen := k.read (O := mode.obs) (fun d => mode.run d)
      closed fixed (fun _ => fixedClosed) eq i
    have g := (rows i).2
    exact (g.2 X x).mp ((z.1 g.1).mp (seen.mpr ((z.1 dark).mpr ok)))
  · intro d
    have h : Sync (SA X) (series f g s e) reference := by
      apply Sync.tape k fixed _ 0
      intro i
      obtain ⟨w,v,p⟩ := rows i
      exact ⟨closed i,fixedClosed,v,dark,⟨fun _ => ⟨_,.refl,loop_root.noLam⟩,fun _ => w⟩,
        ⟨fun _ => ok,fun _ => (p X x).mpr (d i)⟩⟩
    exact fun C => ⟨z.2 (h.fill C id),z.2 (h.fill C id).symm⟩

theorem simultaneous₄ {S} (h : Pi₄ S) :
    ∃ g, PR g ∧ ∀ n, (read (g n) : T).Closed ∧
      (S n ↔ AtFixed (NamedEquiv (SA AnyArg)) (g n)) ∧
      (S n ↔ AtFixed (NamedEquiv HA) (g n)) ∧
      (∀ X : T → Prop, X ident → (∀ t, X t → Normal t) →
        (S n ↔ AtFixed (NamedEquiv (SA X)) (g n))) := by
  obtain ⟨F,k,e⟩ := normal₄.mp h
  obtain ⟨f,a,m⟩ := realTriple (f := fun n i => down (depth (F n i))) (downP k)
  obtain ⟨g,b,r⟩ := realTriple (f := fun n i => rise (depth (F n i))) (riseP k)
  obtain ⟨s,c,u⟩ := Real.succ
  refine ⟨_,(seriesP f g s).encode.num,fun n => ?_⟩
  simp only [AtFixed,Index.recover]
  have j := churchClosed n
  have select {X mode} (x : X ident) (z : projects X mode) :=
    (e n).trans (seriesEq a b c u m r n x z).symm
  exact ⟨streamClosed (startClosed (a.app j) (b.app j) c) c u 0,
    select trivial (relative allPreserved),select trivial heads,
    fun _ x y => select x (relative (normalPreserved y))⟩

theorem compare₄ (E : T → T → Prop)
    (limit : ∀ {a b : Nat → T}, P a → P b → Pi₄ (fun n => E (a n) (b n)))
    (hard : ∀ {S}, Pi₄ S → ∃ g, PR g ∧ ∀ n, S n ↔ AtFixed E (g n)) :
    Complete₄ (AtFixed E) ∧ Complete₄ (AtPair E) := by
  refine ⟨⟨limit P.self.decode (P.const reference),?_⟩,
    ⟨limit P.self.leftN.decode P.self.rightN.decode,?_⟩⟩
  · intro S h
    obtain ⟨_,a,z⟩ := hard h
    exact ⟨_,a.computable,z⟩
  · intro S h
    obtain ⟨_,a,z⟩ := hard h
    refine ⟨_,(a.mk (PR.const (Index.code reference))).computable,fun n => (z n).trans ?_⟩
    simp [AtFixed,AtPair]

end TLCA18.Ber
