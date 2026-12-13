import Spectrum

/-! A numerical enumeration of linked pairs and their common theory. -/
namespace TLCA18.Spectrum
open Interaction T Index Levels Complexity

variable {f : Grid} {n s i j : Nat} {p q : T}

def ok (f : Grid) (n s i : Nat) :=
  decide (i = 0) || (List.range n).all fun j =>
    (List.range (s+1)).any fun k => f (i-1) j k

def marks (f : Grid) (n s : Nat) :=
  ((List.range (s+1)).filter (ok f n s)).map key

theorem ok_iff : ok f n s i = true ↔
    i = 0 ∨ ∀ j, j < n → ∃ k, k ≤ s ∧ f (i-1) j k = true := by
  simp [ok,List.all_eq_true,List.any_eq_true,Nat.lt_succ_iff]

theorem marked (h : p ∈ marks f n s) : ∃ t, p = loop ⬝ t ∧ payload f n t := by
  obtain ⟨k,a,rfl⟩ := List.mem_map.mp h
  have z := ok_iff.mp (List.mem_filter.mp a).2
  refine ⟨_,rfl,k,rfl,z.imp_right ?_⟩
  intro d j l
  obtain ⟨w,_,m⟩ := d j l
  exact ⟨_,m⟩

theorem found (h : payload f n p) : ∃ b, ∀ s, b ≤ s → loop ⬝ p ∈ marks f n s := by
  obtain ⟨i,rfl,a⟩ := h
  have u : ∃ b, ∀ s, b ≤ s → ok f n s i = true := by
    rcases a with e | d
    · exact ⟨0,fun _ _ => ok_iff.mpr (.inl e)⟩
    cases n with
    | zero => exact ⟨0,fun _ _ => ok_iff.mpr (.inr (by simp))⟩
    | succ k =>
      obtain ⟨b,m⟩ := Levels.bound (i := k) (P := fun j l => f (i-1) j l = true)
        (fun j g => d j (Nat.lt_succ_of_le g))
      refine ⟨b,fun s l => ok_iff.mpr (.inr ?_)⟩
      intro j r
      obtain ⟨_,v,w⟩ := m j (Nat.le_of_lt_succ r)
      exact ⟨_,Nat.le_trans v l,w⟩
  obtain ⟨b,y⟩ := u
  refine ⟨max b i,fun s l => List.mem_map.mpr ⟨i,?_,rfl⟩⟩
  exact List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),y s (by omega)⟩

abbrev Entries := List (T × T)

def extend (l : Entries) (m : List T) (s : Nat) : Entries :=
  (T.var s,T.var s) :: (l ++ l.map (fun e => (lam e.1,lam e.2)) ++
    (l.flatMap fun a => l.map fun b => (a.1 ⬝ b.1,a.2 ⬝ b.2)) ++
    m.flatMap fun a => m.map fun b => (a,b))

def listing (f : Grid) (n : Nat) : Nat → Entries
  | 0 => []
  | s+1 => extend (listing f n s) (marks f n s) s

theorem reads (h : (p,q) ∈ listing f n s) : Linked f n p q := by
  induction s generalizing p q with
  | zero => simp [listing] at h
  | succ s ih =>
    simp only [listing,extend,List.mem_cons,List.mem_append,List.mem_map,List.mem_flatMap,
      Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|((a|⟨⟨_,_⟩,v,e⟩)|⟨⟨_,_⟩,v,⟨_,_⟩,w,e⟩)|⟨_,v,_,w,e⟩
    · exact .var _
    · exact ih a
    · obtain ⟨rfl,rfl⟩ := e; exact .lam (ih v)
    · obtain ⟨rfl,rfl⟩ := e; exact .app (ih v) (ih w)
    · obtain ⟨rfl,rfl⟩ := e
      obtain ⟨_,rfl,a⟩ := marked v
      obtain ⟨_,rfl,b⟩ := marked w
      exact .mark trivial trivial a b

theorem later (h : (p,q) ∈ listing f n s) (d : s ≤ i) : (p,q) ∈ listing f n i := by
  induction d with
  | refl => exact h
  | step _ ih => simp [listing,extend,ih]

theorem listed (h : Linked f n p q) : ∃ s, (p,q) ∈ listing f n s := by
  induction h with
  | var i => exact ⟨i+1,List.Mem.head _⟩
  | lam _ ih =>
    obtain ⟨s,d⟩ := ih
    exact ⟨s+1,by simp [listing,extend,List.mem_map,d]⟩
  | app _ _ l r =>
    obtain ⟨s,a⟩ := l
    obtain ⟨t,b⟩ := r
    refine ⟨max s t + 1,?_⟩
    simp only [listing,extend,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inl (.inr ⟨_,later a (Nat.le_max_left s t),_,later b (Nat.le_max_right s t),rfl⟩))
  | mark _ _ a b =>
    obtain ⟨s,l⟩ := found a
    obtain ⟨t,r⟩ := found b
    refine ⟨max s t + 1,?_⟩
    simp only [listing,extend,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr ⟨_,l _ (Nat.le_max_left s t),_,r _ (Nat.le_max_right s t),rfl⟩)

theorem marksP (h : rowPR f) : P (fun z : Nat × Nat => marks f z.1 z.2) := by
  unfold marks ok key
  numeric [h.readAt,P.numeral]

theorem listingP (h : rowPR f) : P (fun z : Nat × Nat => listing f z.1 z.2) := by
  have m := marksP h
  apply P.iter (u := listing f) (s := fun n i l => extend l (marks f n i) i)
    (P.const []) _ (fun _ _ => rfl)
  have e : P (fun z : Entries × List T × Nat => extend z.1 z.2.1 z.2.2) := by
    unfold extend
    numeric []
  exact e.comp (P.self.snd.snd.mk ((m.comp (P.self.fst.mk P.self.snd.fst)).mk P.self.snd.fst))

def atStage (f : Grid) (n : Nat) (p q : T) (s : Nat) :=
  (wave p (L s)).any fun u =>
    (wave q (L (R s))).any fun v => decide ((u,v) ∈ listing f n (R (R s)))

theorem rel_iff : Rel f n p q ↔ ∃ s, atStage f n p q s = true := by
  simp only [atStage,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,_,a,b,h⟩
    obtain ⟨i,x⟩ := wave_complete a
    obtain ⟨j,y⟩ := wave_complete b
    obtain ⟨k,z⟩ := listed h
    exact ⟨pair i (pair j k),_,by simpa,_,by simpa,by simpa⟩
  · rintro ⟨_,_,a,_,b,h⟩
    exact ⟨_,_,wave_sound a,wave_sound b,reads h⟩

theorem stageP (h : rowPR f) :
    P (fun z : Nat × T × T × Nat => atStage f z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold atStage
  apply P.any (P.self.snd.fst.waveN P.self.snd.snd.snd.leftN)
  apply P.any (P.self.fst.snd.snd.fst.waveN P.self.fst.snd.snd.snd.rightN.leftN)
  exact (P.self.fst.snd.mk P.self.snd).mem ((listingP h).comp
    (P.self.fst.fst.fst.mk P.self.fst.fst.snd.snd.snd.rightN.rightN))

end TLCA18.Spectrum
