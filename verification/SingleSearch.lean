import Certificates

/-! The single-search numbering. Program e on input x tests the
primitive recursive scheme e on (x,0), (x,1), ... in order. Its first
nonzero result y+1 gives output y. Otherwise the program is undefined. -/
namespace TLCA18.Index
open Scheme

def Run (e x y : Nat) :=
  ∃ k, eval e (pair x k) = y+1 ∧ ∀ i, i < k → eval e (pair x i) = 0

theorem deterministic {e x y z} (a : Run e x y) (b : Run e x z) : y = z := by
  obtain ⟨i,u,r⟩ := a
  obtain ⟨j,v,s⟩ := b
  have p : ¬ i < j := fun h => Nat.succ_ne_zero y (u.symm.trans (s i h))
  have q : ¬ j < i := fun h => Nat.succ_ne_zero z (v.symm.trans (r j h))
  have : i = j := by omega
  subst j
  exact Nat.succ.inj (u.symm.trans v)

/-- One common certificate covers the first k+1 tests. -/
theorem prefixProof (e x k : Nat) : ∃ l, ∀ i, i ≤ k →
    (e,pair x i,eval e (pair x i)) ∈ verify l := by
  induction k with
  | zero =>
    obtain ⟨l,_,g⟩ := derives e (pair x 0) []
    exact ⟨l,fun i a => (Nat.eq_zero_of_le_zero a).symm ▸ g⟩
  | succ k ih =>
    obtain ⟨l,a⟩ := ih
    obtain ⟨m,b,c⟩ := derives e (pair x (k+1)) l
    exact ⟨m,fun i h => if d : i = k+1 then d.symm ▸ c else b (a i (by omega))⟩

def checkRun (e x k y : Nat) (d : DB) :=
  decide ((e,pair x k,y+1) ∈ d) &&
    (List.range k).all (fun i => decide ((e,pair x i,0) ∈ d))

theorem runP : P (fun z : Nat × Nat × Nat × Nat × DB =>
    checkRun z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  unfold checkRun
  numeric []

/-- The stage is a certificate code, not a time estimate. -/
def sim (e x s : Nat) :=
  if checkRun e x (L s) (L (R s)) (verify (read (R (R s)))) then L (R s) + 1 else 0

theorem simP : P (fun z : Three => sim z.1 z.2.1 z.2.2) := by
  unfold sim
  exact (runP.comp (P.self.fst.mk (P.self.snd.fst.mk
    (P.self.snd.snd.leftN.mk (P.self.snd.snd.rightN.leftN.mk
      (verifyP.comp P.self.snd.snd.rightN.rightN.decode)))))).select
    (P.self.snd.snd.rightN.leftN.plus (P.const 1)) (P.const 0)

theorem exactRun {e x y} : Answers sim e x y ↔ Run e x y := by
  constructor
  · rintro ⟨s,h⟩
    unfold sim at h
    split at h
    · rename_i r
      simp only [checkRun,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at r
      exact ⟨L s,(verified _ _ _ _ r.1).trans h,fun i d => verified _ _ _ _ (r.2 i d)⟩
    · contradiction
  · rintro ⟨k,r,u⟩
    obtain ⟨l,a⟩ := prefixProof e x k
    have b : checkRun e x k y (verify l) = true := by
      simp only [checkRun,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
      exact ⟨r ▸ a k (Nat.le_refl _),fun i h => u i h ▸ a i (Nat.le_of_lt h)⟩
    exact ⟨pair k (pair y (code l)),by simp [sim,b]⟩

/-- Insert a literal parameter and emit the answer already at search input zero. -/
theorem specialize {f} (h : PR f) :
    ∃ g, PR g ∧ ∀ n x, Run (g n) x (f (pair n x)) := by
  obtain ⟨e,q⟩ := expresses (h.comp (PR.fst.mk PR.snd.l)).inc
  exact ⟨fixArg e,fixPR e,fun n x =>
    ⟨0,by rw [fixed,q]; simp,fun i a => (Nat.not_lt_zero i a).elim⟩⟩

def programs : Numbering where
  sim := sim
  bounded := simP
  unique a b := deterministic (exactRun.mp a) (exactRun.mp b)
  insert h := by
    obtain ⟨g,p,u⟩ := specialize h
    exact ⟨g,p,fun n x => exactRun.mpr (u n x)⟩

/-- The graph has a primitive recursive verifier with one existential
natural witness. No totality or decidability is imposed on the domain. -/
def EnumerableGraph (G : Nat → Nat → Prop) :=
  ∃ r, PR r ∧ ∀ x y, G x y ↔ ∃ s, r (pair x (pair y s)) = 1

def SingleValued (G : Nat → Nat → Prop) := ∀ x y z, G x y → G x z → y = z

private theorem least {D : Nat → Prop} (w : ∃ i, D i) :
    ∃ n, D n ∧ ∀ i, i < n → ¬ D i := by
  obtain ⟨k,a⟩ := w
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ i, i < k ∧ D i
    · obtain ⟨i,d,b⟩ := h
      exact ih _ d b
    · exact ⟨k,a,fun i d b => h ⟨i,d,b⟩⟩

theorem universal (G : Nat → Nat → Prop) :
    (∃ e, ∀ x y, G x y ↔ Run e x y) ↔ SingleValued G ∧ EnumerableGraph G := by
  constructor
  · rintro ⟨e,h⟩
    refine ⟨fun x y z a b => deterministic ((h _ _).mp a) ((h _ _).mp b),?_⟩
    have r : P (fun n : Nat => decide (sim e (L n) (R (R n)) = L (R n) + 1)) :=
      (programs.simulate (P.const e) P.self.leftN P.self.rightN.rightN).test
        (P.self.rightN.leftN.plus (P.const 1))
    refine ⟨_,r.unary,fun x y => ?_⟩
    change G x y ↔ ∃ s, code (decide
      (sim e (L (pair x (pair y s))) (R (R (pair x (pair y s)))) =
        L (R (pair x (pair y s)))+1)) = 1
    simp only [left,right,codeBit,decide_eq_true_eq]
    exact (h x y).trans exactRun.symm
  · rintro ⟨single,r,p,d⟩
    have q := (p.equal (PR.const 1)).branch (PR.const 0) PR.snd.l.inc
    obtain ⟨e,eq⟩ := expresses q
    have step (x n : Nat) :
        eval e (pair x n) = if r (pair x n) = 1 then L n + 1 else 0 := by
      rw [eq]; simp only [right]
      by_cases h : r (pair x n) = 1 <;> simp [h]
    refine ⟨e,fun x y => ?_⟩
    constructor
    · intro a
      obtain ⟨s,t⟩ := (d x y).mp a
      obtain ⟨n,b,u⟩ := least (D := fun n => r (pair x n) = 1) ⟨pair y s,t⟩
      have w : G x (L n) := (d _ _).mpr ⟨R n,by rw [join]; exact b⟩
      refine ⟨n,?_,fun i j => ?_⟩
      · rw [step,ite_eq_left b,single _ _ _ w a]
      · rw [step,ite_eq_right (u _ j)]
    · rintro ⟨n,b,_⟩
      rw [step] at b
      split at b
      · rename_i a
        exact (d _ _).mpr ⟨R n,by rw [← Nat.succ.inj b,join]; exact a⟩
      · contradiction

theorem computes_iff (g : Nat → Nat) :
    Computable g ↔ ∃ e, ∀ x, Run e x (g x) := by
  constructor
  · intro h
    obtain ⟨e,r⟩ := (universal (fun x y => g x = y)).mpr
      ⟨fun _ _ _ a b => a.symm.trans b,h⟩
    exact ⟨e,fun x => (r _ _).mp rfl⟩
  · rintro ⟨e,h⟩
    exact programs.program_graph (e := e) (fun x => exactRun.mpr (h x))

end TLCA18.Index
