import PairedLink

/-! One cumulative enumeration serves two purposes. For frames the
external parameter is a level. For the oracle algorithm it codes a
finite list of already obtained answers. -/
namespace TLCA18.Paired
open Interaction T Index Spectrum Oracle

def permits (f : Grid) (n i : Nat) := ∃ w, f n i w = true

def grant (f : Grid) (n s : Nat) : T × T :=
  if decide (L (L s) = L (L (R s))) && f n (L (L s)) (R (R s)) then
    (key (L s),key (L (R s))) else (.var s,.var s)

def expand (l : Entries) (v : T × T) (s : Nat) : Entries :=
  (T.var s,T.var s) :: v :: (l ++ l.map (fun e => (lam e.1,lam e.2)) ++
    (l.flatMap fun a => l.map fun b => (a.1 ⬝ b.1,a.2 ⬝ b.2)))

def table (f : Grid) (n : Nat) : Nat → Entries
  | 0 => []
  | s+1 => expand (table f n s) (grant f n s) s

variable {f : Grid} {n s i : Nat} {p q : T}

theorem correct (h : (p,q) ∈ table f n s) : Match (permits f n) p q := by
  induction s generalizing p q with
  | zero => simp [table] at h
  | succ s ih =>
    simp only [table,expand,List.mem_cons,List.mem_append,List.mem_map,List.mem_flatMap,
      Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|e|(a|⟨⟨_,_⟩,v,e⟩)|⟨⟨_,_⟩,v,⟨_,_⟩,w,e⟩
    · exact .var _
    · unfold grant at e
      split at e
      · rename_i z
        simp only [Bool.and_eq_true,decide_eq_true_eq] at z
        cases e
        exact .swap z.1 ⟨_,z.2⟩
      · cases e; exact .var _
    · exact ih a
    · obtain ⟨rfl,rfl⟩ := e; exact .lam (ih v)
    · obtain ⟨rfl,rfl⟩ := e; exact .app (ih v) (ih w)

theorem persist (h : (p,q) ∈ table f n s) (d : s ≤ i) : (p,q) ∈ table f n i := by
  induction d with
  | refl => exact h
  | step _ ih => simp [table,expand,ih]

theorem listedMatch (h : Match (permits f n) p q) : ∃ s, (p,q) ∈ table f n s := by
  induction h with
  | var i => exact ⟨i+1,List.Mem.head _⟩
  | lam _ ih =>
    obtain ⟨s,d⟩ := ih
    exact ⟨s+1,by simp [table,expand,List.mem_map,d]⟩
  | app _ _ l r =>
    obtain ⟨s,a⟩ := l
    obtain ⟨t,b⟩ := r
    refine ⟨max s t + 1,?_⟩
    simp only [table,expand,List.mem_cons,List.mem_append,List.mem_flatMap,List.mem_map]
    exact .inr (.inr (.inr ⟨_,persist a (Nat.le_max_left s t),_,persist b (Nat.le_max_right s t),rfl⟩))
  | @swap i j e d =>
    obtain ⟨w,g⟩ := d
    refine ⟨pair i (pair j w) + 1,?_⟩
    simp only [table,expand,List.mem_cons]
    exact .inr (.inl (by simp [grant,e,show f n (L j) w = true by rwa [← e]]))

theorem tableP (h : rowPR f) : P (fun z : Nat × Nat => table f z.1 z.2) := by
  have m : P (fun z : Nat × Nat => grant f z.1 z.2) := by
    have i : P (fun z : Nat × Nat => L z.2) := P.self.snd.leftN
    have j : P (fun z : Nat × Nat => L (R z.2)) := P.self.snd.rightN.leftN
    exact ((i.leftN.test j.leftN).conj (h.readAt P.self.fst i.leftN
      P.self.snd.rightN.rightN)).select
        (((P.const loop).app i.numeral).mk ((P.const loop).app j.numeral))
        (P.self.snd.var.mk P.self.snd.var)
  apply P.iter (u := table f) (s := fun n i l => expand l (grant f n i) i)
    (P.const []) _ (fun _ _ => rfl)
  have e : P (fun z : Entries × (T × T) × Nat => expand z.1 z.2.1 z.2.2) := by
    unfold expand
    numeric []
  exact e.comp (P.self.snd.snd.mk ((m.comp (P.self.fst.mk P.self.snd.fst)).mk P.self.snd.fst))

/-- The first endpoint stays fixed and the second one may reduce. -/
def ToTarget (A : Pred) (p q : T) := ∃ v, Red q v ∧ Match A p v

def probe (f : Grid) (n : Nat) (p q : T) (s : Nat) :=
  (wave q (L s)).any fun v => decide ((p,v) ∈ table f n (R s))

theorem probe_iff : ToTarget (permits f n) p q ↔ ∃ s, probe f n p q s = true := by
  simp only [probe,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨_,d,h⟩
    obtain ⟨i,x⟩ := wave_complete d
    obtain ⟨j,y⟩ := listedMatch h
    exact ⟨pair i j,_,by simpa,by simpa⟩
  · rintro ⟨_,_,a,b⟩
    exact ⟨_,wave_sound a,correct b⟩

theorem probeP (h : rowPR f) :
    P (fun z : Nat × T × T × Nat => probe f z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  unfold probe
  apply P.any (P.self.snd.snd.fst.waveN P.self.snd.snd.snd.leftN)
  exact (P.self.fst.snd.fst.mk P.self.snd).mem ((tableP h).comp
    (P.self.fst.fst.mk P.self.fst.snd.snd.snd.rightN))

end TLCA18.Paired
