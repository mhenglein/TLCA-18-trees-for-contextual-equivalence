import TopCodes
import TopSync
import BerBound

/-! The top observation is Σ₂. A witness names a reduct that can never
reach another whole-term redex. This works even for open inputs. -/
namespace TLCA18.Ber
open Interaction T Index Levels

def redex (p : T) : Bool :=
  splitT p (fun _ => false) (fun _ => false) fun f _ =>
    splitT f (fun _ => false) (fun _ => true) (fun _ _ => false)

theorem redex_iff (t : T) : redex t = true ↔ ∃ b a, t = lam b ⬝ a := by
  cases t with
  | var | lam => simp [redex,splitT]
  | app p q => cases p <;> simp [redex,splitT]

def topAt (p : T) (j k : Nat) :=
  let q : T := read (R j)
  decide (q ∈ wave p (L j)) && !(wave q k).any redex

theorem top_iff (p : T) : Top p ↔ ∃ j, ∀ k, topAt p j k = true := by
  have h : Top p ↔ ¬ Root p := by rw [root_iff,Classical.not_not]
  rw [h]
  simp only [topAt,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    Bool.eq_false_iff]
  constructor
  · intro bad
    have miss : ∃ u, Red p u ∧ ¬ ∃ b a, Red u (lam b ⬝ a) := by
      apply Classical.byContradiction
      exact fun n => bad (fun u h => Classical.byContradiction (fun d => n ⟨u,h,d⟩))
    obtain ⟨u,r,v⟩ := miss
    obtain ⟨n,d⟩ := wave_complete r
    refine ⟨pair n (code u),fun k => ?_⟩
    simp only [left,right,Index.recover]
    refine ⟨d,?_⟩
    intro hit
    obtain ⟨_,m,t⟩ := List.any_eq_true.mp hit
    obtain ⟨_,_,rfl⟩ := (redex_iff _).mp t
    exact v ⟨_,_,wave_sound m⟩
  · rintro ⟨j,d⟩ r
    obtain ⟨_,_,e⟩ := r _ (wave_sound (d 0).1)
    obtain ⟨k,a⟩ := wave_complete e
    exact (d k).2 (List.any_eq_true.mpr ⟨_,a,(redex_iff _).mpr ⟨_,_,rfl⟩⟩)

def contextTest (p : Nat → T) (e i j k : Nat) :=
  topAt ((context (read i)).fill (p e) id) j k

theorem contextTestP {p : Nat → T} (a : P p) : MatrixPR (contextTest p) := by
  have h : P redex := by unfold redex; numeric []
  have b : P (fun z : Four => (context (read z.2.1)).fill (p z.1) id) :=
    fillP.comp (P.self.snd.fst.decode.mk (a.comp P.self.fst))
  have q : P (fun z : Four => (read (R z.2.2.1) : T)) := P.self.snd.snd.fst.rightN.decode
  apply P.conj (q.mem (b.waveN P.self.snd.snd.fst.leftN))
  exact ((q.waveN P.self.snd.snd.snd).any (h.comp P.self.snd)).neg

theorem topUpper {a b : Nat → T} (h : P a) (k : P b) :
    Pi₃ (fun n => NamedEquiv Top (a n) (b n)) := by
  have eq (n) : NamedEquiv Top (a n) (b n) ↔
      ∀ i, (∃ j, ∀ t, contextTest a n i j t = true) ↔
        ∃ j, ∀ t, contextTest b n i j t = true := by
    apply (named_equiv .top).trans
    change EquivAt Top _ _ ↔ _
    rw [encodedContexts]
    simp only [top_iff,contextTest]
  simp only [eq]
  exact equalTests (contextTestP h) (contextTestP k)

theorem emptyTop (p q) : NamedEquiv (SA (fun _ => False)) p q ↔ NamedEquiv Top p q := by
  have e (t) : SA (fun _ => False) t ↔ ¬ Top t := by
    rw [← root_iff]
    constructor
    · rintro ⟨_,d,a⟩
      cases a with
      | root r => exact (root_red d).mpr r
      | app _ k => contradiction
    · exact fun r => ⟨_,.refl,.root r⟩
  have neg (u v : Prop) : (¬u ↔ ¬v) ↔ (u ↔ v) :=
    ⟨fun h => by simpa only [Classical.not_not] using not_congr h,not_congr⟩
  simp only [NamedEquiv,e,neg]

end TLCA18.Ber
