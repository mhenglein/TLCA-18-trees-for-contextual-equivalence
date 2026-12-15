import TwoBoxes

/-! Reports on hypothetical oracles. The terminal setting alone
needs to satisfy Correct. See WitnessPatterns for the unrestricted case. -/
namespace TLCA18.Two
open Index Oracle Divergent Witness

def Start (e : Ticket) (r : Nat) (c : Box) (a : StartData) :=
  initial e r c a ∧ Fit r c a.1

def Loop (e : Ticket) (r : Nat) (c : Box) (v : CycleData) :=
  cycle e r c v ∧ Fit r c v.1 ∧ Few (points v.2.1) ∧
    Few (points v.2.2.1) ∧ Few (points v.2.2.2.1)

def Report (e : Ticket) (r : Nat) (w : Word) (d : Box) (j z : Nat) :=
  Gain w z ∧ hit e r d [j] z

def Shot (e : Ticket) (r : Nat) (w : Word) (c : Box) (j : Nat) (v : Box × Nat) :=
  Fit r c v.1 ∧ Report e r w v.1 j v.2

def Finish (e : Ticket) (r : Nat) (w : Word) (c y : Box) :=
  ∃ d, Fit r c d ∧ ∃ j, j < d.1 ∧
    (((¬ ∃ v, Shot e r w d j v) ∧ y = edit d r [j]) ∨
     ∃ k z t, k < d.1 ∧ j ≠ k ∧ L z = L t ∧ Report e r w d j z ∧
       Report e r w d k t ∧ y = edit d r [j,k])

variable {e : Ticket} {T : Pred} {r i j z m n : Nat} {a b l w : Word} {c d y : Box}

theorem seedExists (u : Correct e T) (h : Keep r c T) (gd : Good c) (width : Width T)
    (f : ¬ dom T r) : ∃ v, Start e r c v := by
  obtain ⟨m,w,a⟩ := u.seed f
  obtain ⟨d,t,b,x⟩ := reflect h gd width m
  have q := x.edit r zero
  rw [erase_empty f] at q
  exact ⟨(d,w),⟨t.good,t.off,a.move q b⟩,t⟩

theorem persist (u : Correct e T) (h : Keep r c T) (gd : Good c) (width : Width T)
    (none : ¬ ∃ v, Loop e r c v) (fl : Few (points l)) (sub : ∀ j ∈ l, T (pair r j))
    (a : Says m (put T r (points l)) (yes e) z) : value e z := by
  apply Classical.byContradiction
  intro noBit
  obtain ⟨n,b⟩ := says_of ((u.neg z).mp noBit)
  obtain ⟨d,t,v,x⟩ := reflect h gd width (max (r+1) (max (code l) (max m n)))
  have sm := small_code l
  have inc : Middle l (cols d.2 r) l := by
    intro j y _
    apply mem_cols.mpr
    exact (x.bit r (by omega) j (by have := sm j y; omega)).mp (sub j y)
  have k : Small d.1 l := sm.lift (by omega)
  have p : hit e r d l z := a.move ((x.cut (by omega : m ≤ _)).edit _ _) (by omega)
  refine none ⟨(d,l,cols d.2 r,l,z),⟨t.good,t.off,k,t.good.small r,k,inc,p,.inl ?_,p⟩,
    t,fl,by rw [points_cols]; exact t.width _,fl⟩
  simp only [points_cols,put_row]
  exact b.move (x.cut (by omega)) (by omega)

/-- Two separate blocks with a common gain would give a return through
the empty setting. -/
theorem separate (h : Keep r c T) (gd : Good c) (width : Width T) (none : ¬ ∃ v, Loop e r c v)
    (a₀ : Seed e c.1 (put T r zero) r w) (y : Gain w z)
    (fa : Few (points a)) (fb : Few (points b))
    (dis : ∀ j ∈ a, j ∈ b → False)
    (p : Says m (put T r (points a)) (yes e) z)
    (q : Says n (put T r (points b)) (yes e) z) : False := by
  obtain ⟨d,t,v,x⟩ := reflect h gd width (max c.1 (max (code a) (max (code b) (max m n))))
  refine none ⟨(d,a,[],b,z),⟨t.good,t.off,(small_code a).lift (by omega : code a ≤ d.1),by simp [Small],
    (small_code b).lift (by omega : code b ≤ d.1),fun j u l => (dis j u l).elim,
    p.move ((x.cut (by omega : m ≤ _)).edit _ _) (by omega : m ≤ d.1),?_,
    q.move ((x.cut (by omega : n ≤ _)).edit _ _) (by omega : n ≤ d.1)⟩,t,fa,fewNil,fb⟩
  simp only [points_nil]
  exact (a₀.zero y).move ((x.cut (by omega : c.1 ≤ _)).edit _ _) (by omega)


/-- Earlier oracle answers are replayed on a restored setting, never
by pretending that the new membership bit has its old value. -/
def Fixed (c : Box) (T : Pred) :=
  ∀ i, i < c.1 → ∀ j, points c.2 (pair i j) ↔ T (pair i j)

theorem Fixed.keep (h : Fixed (edit d r l) T) : Keep r d T := by
  intro i v n j
  simpa [edit,n] using h i v j

theorem Fixed.here (h : Fixed (edit d r l) T) (v : r < d.1) (j) :
    T (pair r j) ↔ j ∈ l := by
  change T (pair r j) ↔ points l j
  simpa only [edit,points_setRow,put_here] using (h r v j).symm

theorem finishFails (u : Correct e T) (width : Width T) (unique : UniqueWitnesses (value e))
    (v : r < c.1) (gd : Good c) (s : Seed e c.1 (put (points c.2) r zero) r w)
    (none : ¬ ∃ x, Loop e r c x) (f : Finish e r w c y) (p : Fixed y T) : False := by
  obtain ⟨d,h,j,b,t⟩ := f
  have rlt := Nat.lt_of_lt_of_le v h.le
  rcases t with ⟨failed,rfl⟩ | ⟨k,z,t,_,ne,eq,⟨g,a⟩,⟨_,q⟩,rfl⟩
  · have keep := h.chain p.keep
    have seed := s.move keep.away (Nat.le_refl _)
    have old (z) (x : Says c.1 (put T r zero) (yes e) z) : value e z :=
      persist u keep gd width none fewNil (by simp) (by simpa using x)
    obtain ⟨z,g,t⟩ := u.gain ⟨j,(p.here rlt _).mpr (by simp)⟩ seed old
    obtain ⟨m,k⟩ := says_of ((u.pos _).mp t)
    obtain ⟨b',fit,le,n⟩ := reflect p.keep h.good width m
    have same : points [j] = row T r := funext fun x => propext (p.here rlt x).symm
    refine failed ⟨(b',z),fit,g,?_⟩
    change Says b'.1 (put (points b'.2) r (points [j])) (yes e) z
    have a := n.edit r (points [j])
    rw [same,put_row] at a
    rw [same]
    exact k.move a le
  · have keep := h.chain p.keep
    have seed := s.move keep.away (Nat.le_refl _)
    have left := Says.move a (p.keep.away.edit _) (Nat.le_refl _)
    have right := Says.move q (p.keep.away.edit _) (Nat.le_refl _)
    have x := persist u keep gd width none (fewOne j)
      (by intro i hi; rw [p.here rlt]; simp only [List.mem_singleton] at hi; simp [hi]) left
    have y := persist u keep gd width none (fewOne k)
      (by intro i hi; rw [p.here rlt]; simp only [List.mem_singleton] at hi; simp [hi]) right
    have same : z = t := by
      have a : value e (pair (L z) (R z)) := by simpa using x
      have b : value e (pair (L z) (R t)) := by rw [eq,Index.join]; exact y
      have zz := congrArg (pair (L z)) (unique _ _ _ a b)
      exact (Index.join z).symm.trans (zz.trans (by rw [eq,Index.join]))
    subst t
    exact separate keep gd width none seed g (fewOne j) (fewOne k)
      (by simp; exact ne) left right

end TLCA18.Two
