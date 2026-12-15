import TwoChoice

/-! Costs of uniform searches. Test the equality of frozen rows by
two inclusions on lists, without quantifying effectively over a limit. -/
namespace TLCA18.Two
open Index Oracle Divergent Witness

variable {α : Type} [Enc α] {r j : α → Nat} {l w : α → Word} {c d : α → Box}
  {e : α → Ticket}

theorem fewCheck (p : P l) : Testable (fun x => Few (points (l x))) := by
  unfold Few points
  apply allIn (q := fun x a => ∀ b ∈ l x, ∀ k ∈ l x, a ≠ b → a ≠ k → b = k) p
  apply allIn (q := fun (x : α × Nat) b => ∀ k ∈ l x.1, x.2 ≠ b → x.2 ≠ k → b = k)
    (p.comp P.self.fst)
  apply allIn (q := fun (x : (α × Nat) × Nat) k =>
    x.1.2 ≠ x.2 → x.1.2 ≠ k → x.2 = k) (p.comp P.self.fst.fst)
  exact (isEq P.self.fst.fst.snd P.self.fst.snd).neg.imp
    ((isEq P.self.fst.fst.snd P.self.snd).neg.imp (isEq P.self.fst.snd P.self.snd))

theorem widthCheck (p : P l) : Testable (fun x => Width (points (l x))) := by
  have k := allIn (q := fun x z => Few (points (cols (l x) (L z)))) p
    (fewCheck (colsP (p.comp P.self.fst) P.self.snd.leftN))
  obtain ⟨_,a,b⟩ := k
  refine verified a fun x => (b x).trans ?_
  simp only [points_cols]
  constructor
  · intro h i j w
    have t := h (pair i j) w
    rw [left] at t
    exact t j w
  · exact fun h z _ => h (L z)

theorem keepCheck (v : P r) (p : P c) (q : P d) :
    Testable (fun x => Keep (r x) (c x) (points (d x).2)) := by
  let sub (x : α) (a b : Word) := ∀ z ∈ a, L z < (c x).1 → L z ≠ r x → z ∈ b
  have test {a b : α → Word} (u : P a) (s : P b) :
      Testable (fun x => sub x (a x) (b x)) :=
    allIn (q := fun x z => L z < (c x).1 → L z ≠ r x → z ∈ b x) u
      ((ltCheck P.self.snd.leftN (p.fst.comp P.self.fst)).imp
        ((isEq P.self.snd.leftN (v.comp P.self.fst)).neg.imp (memCheck P.self.snd (s.comp P.self.fst))))
  obtain ⟨_,t,h⟩ := (test p.snd q.snd).and (test q.snd p.snd)
  refine verified t fun x => (h x).trans ?_
  constructor
  · rintro ⟨a,b⟩ i k n z
    exact ⟨fun e => a _ e (by simpa) (by simpa),fun e => b _ e (by simpa) (by simpa)⟩
  · intro g
    constructor
    · intro z e b n
      simpa [points] using (g _ b n (R z)).mp (by simpa [points])
    · intro z e b n
      simpa [points] using (g _ b n (R z)).mpr (by simpa [points])

theorem fitCheck (v : P r) (p : P c) (q : P d) : Testable (fun x => Fit (r x) (c x) (d x)) := by
  obtain ⟨_,a,b⟩ := (goodCheck q).and ((widthCheck q.snd).and
    ((leCheck p.fst q.fst).and (keepCheck v p q)))
  exact verified a fun x => (b x).trans
    ⟨fun ⟨g,u,h,k⟩ => ⟨g,u,h,k⟩,fun t => ⟨t.good,t.width,t.le,t.keep⟩⟩

theorem startTest {a : α → StartData} (u : P e) (v : P r) (p : P c) (h : P a) :
    Semi first (fun x => Start (e x) (r x) (c x) (a x)) :=
  (initialCost u v p h).and (fitCheck v p h.fst).semi

theorem loopTest {a : α → CycleData} (u : P e) (v : P r) (p : P c) (h : P a) :
    Semi first (fun x => Loop (e x) (r x) (c x) (a x)) :=
  (cycleCost u v p h).and ((fitCheck v p h.fst).semi.and
    ((fewCheck h.snd.fst).semi.and ((fewCheck h.snd.snd.fst).semi.and
      (fewCheck h.snd.snd.snd.fst).semi)))

theorem reportTest {z : α → Nat} (u : P e) (v : P r) (l : P w) (p : P c) (a : P j) (b : P z) :
    Semi first (fun x => Report (e x) (r x) (w x) (c x) (j x) (z x)) :=
  (gainCheck l b).semi.and (hitCost u v p (a.cons (P.const [])) b)

theorem shotTest {s : α → Box × Nat} (u : P e) (v : P r) (l : P w) (p : P c) (a : P j)
    (h : P s) : Semi first (fun x => Shot (e x) (r x) (w x) (c x) (j x) (s x)) :=
  (fitCheck v p h.fst).semi.and (reportTest u v l h.fst a h.snd)

end TLCA18.Two
