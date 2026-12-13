import ActiveHard
import TopResult

/-! Comparing two Σ₃ predicates on all capturing contexts adds a single
universal quantifier. Allow both polarities of the comparison. -/
namespace TLCA18.Ber
open Interaction T Index

variable {f g : Matrix₄}

theorem apply₄ {α : Type} [Enc α] {a b c d e : α → Nat}
    (h : TablePR f) (u : P a) (v : P b) (w : P c) (x : P d) (y : P e) :
    P (fun z => f (a z) (b z) (c z) (d z) (e z)) :=
  P.comp h (u.mk (v.mk (w.mk (x.mk y))))

def wins (f : Matrix₄) (e i : Nat) := ∃ j, ∀ k, ∃ l, f e i j k l = true

def contest (f g : Matrix₄) (e i y z w : Nat) :=
  !(f e (L i) (R i) (L y) (L z)) || g e (L i) (R y) (R z) w

theorem contestP (a : TablePR f) (b : TablePR g) : TablePR (contest f g) := by
  unfold TablePR contest
  numeric [apply₄ a,apply₄ b]

theorem contest_iff (f g : Matrix₄) (e) :
    accepts (contest f g) e ↔ ∀ i, wins f e i → wins g e i := by
  constructor
  · rintro h i ⟨j,d⟩
    obtain ⟨y,w⟩ := h (pair i j)
    refine ⟨R y,fun k => ?_⟩
    obtain ⟨t,b⟩ := d (L y)
    obtain ⟨l,c⟩ := w (pair t k)
    exact ⟨l,by simpa [contest,b] using c⟩
  · intro h i
    by_cases a : ∀ k, ∃ l, f e (L i) (R i) k l = true
    · obtain ⟨j,d⟩ := h (L i) ⟨R i,a⟩
      refine ⟨pair 0 j,fun z => ?_⟩
      obtain ⟨l,b⟩ := d (R z)
      exact ⟨l,by simp [contest,b]⟩
    · have bad : ∃ k, ∀ l, f e (L i) (R i) k l = false := by
        apply Classical.byContradiction
        exact fun m => a (fun k => Classical.byContradiction (fun n =>
          m ⟨k,fun l => Bool.eq_false_iff.mpr (fun w => n ⟨l,w⟩)⟩))
      obtain ⟨k,w⟩ := bad
      exact ⟨pair k 0,fun z => ⟨0,by simp [contest,w]⟩⟩

theorem bothWays (a : TablePR f) (b : TablePR g) :
    Pi₄ (fun e => ∀ i, wins f e i ↔ wins g e i) := by
  let test := fun e i j k l => if decide (L i = 0) then
    contest f g e (R i) j k l else contest g f e (R i) j k l
  apply normal₄.mpr
  refine ⟨test,?_,?_⟩
  · have u := contestP a b
    have v := contestP b a
    unfold TablePR test
    apply P.select (P.self.snd.fst.leftN.test (P.const 0))
    · exact P.comp u (P.self.fst.mk (P.self.snd.fst.rightN.mk P.self.snd.snd))
    · exact P.comp v (P.self.fst.mk (P.self.snd.fst.rightN.mk P.self.snd.snd))
  · intro e
    constructor
    · intro m i
      by_cases d : L i = 0
      · simpa [test,d] using (contest_iff f g e).mpr (fun i => (m i).mp) (R i)
      · simpa [test,d] using (contest_iff g f e).mpr (fun i => (m i).mpr) (R i)
    · intro h i
      have c : accepts (contest f g) e := fun j => by simpa [test] using h (pair 0 j)
      have d : accepts (contest g f) e := fun j => by simpa [test] using h (pair 1 j)
      exact ⟨(contest_iff f g e).mp c i,(contest_iff g f e).mp d i⟩

abbrev Stage₃ := T → Nat → Nat → Nat → Bool
def termPR (r : Stage₃) := P (fun z : T × Nat × Nat × Nat => r z.1 z.2.1 z.2.2.1 z.2.2.2)

def wrap (r : Stage₃) (a : Nat → T) (e i : Nat) :=
  r ((context (read i)).fill (a e) id)

theorem wrapPR {r a} (h : termPR r) (x : P a) : TablePR (wrap r a) :=
  P.comp h ((fillP.comp (P.self.snd.fst.decode.mk (x.comp P.self.fst))).mk P.self.snd.snd)

theorem context₄ (mode : Mode)
    (test : ∃ r, termPR r ∧ ∀ t, mode.obs t ↔ ∃ j, ∀ k, ∃ l, r t j k l = true)
    {a b : Nat → T} (x : P a) (y : P b) :
    Pi₄ (fun e => NamedEquiv mode.obs (a e) (b e)) := by
  obtain ⟨r,h,u⟩ := test
  have eq (e) : NamedEquiv mode.obs (a e) (b e) ↔
      ∀ i, wins (wrap r a) e i ↔ wins (wrap r b) e i := by
    rw [named_equiv mode,encodedContexts]
    simp only [u,wins,wrap]
  simp only [eq]
  exact bothWays (wrapPR h x) (wrapPR h y)

end TLCA18.Ber
