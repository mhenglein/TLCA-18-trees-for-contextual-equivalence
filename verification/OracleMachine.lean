import OracleHierarchy

/-! Deterministic adaptive oracle machines. One register contains the
entire coded configuration. The next query can depend on all past
replies. Outputs 1 and 2 denote yes and no. Other values mean wait. -/
namespace TLCA18.Oracle
open Index

structure Machine where
  start : Nat → Nat
  ask : Nat → Nat
  step : Nat × Nat → Nat
  out : Nat → Nat
  startP : P start
  askP : P ask
  stepP : P step
  outP : P out

namespace Machine

def run (m : Machine) (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => m.start x
  | t+1 =>
    let u := m.run f x t
    m.step (u,f (m.ask u))

noncomputable def oracle (B : Pred) (i : Nat) := code (Degree.bit (B i))

def gives (m : Machine) (B : Pred) (x y : Nat) :=
  ∃ t, m.out (m.run (oracle B) x t) = y

def Decides (m : Machine) (B A : Pred) :=
  (∀ n, A n ↔ m.gives B n 1) ∧ (∀ n, ¬ A n ↔ m.gives B n 2)

variable (m : Machine) {f g : Nat → Nat} {x t k : Nat}

theorem same (h : ∀ i, i < t → f (m.ask (m.run f x i)) = g (m.ask (m.run f x i))) :
    m.run f x t = m.run g x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have d := ih (fun i b => h i (by omega))
    rw [run,run]
    rw [h t (by omega),d]

def check (m : Machine) (y x : Nat) (l : List Nat) (t : Nat) :=
  (List.range t).all (fun i => !(decide (l.length - m.ask (m.run (lookup l) x i) = 0))) &&
    decide (m.out (m.run (lookup l) x t) = y)

theorem runP : P (fun p : (Nat × List Nat) × Nat =>
    m.run (lookup p.1.2) p.1.1 p.2) := by
  apply P.iter (u := fun z : Nat × List Nat => m.run (lookup z.2) z.1)
    (s := fun z _ u => m.step (u,lookup z.2 (m.ask u)))
  · exact m.startP.comp P.self.fst
  · exact m.stepP.comp (P.self.snd.snd.mk
      (lookupP P.self.fst.snd (m.askP.comp P.self.snd.snd)))
  · intro z i; rfl

theorem checkP (y : Nat) :
    P (fun p : Nat × List Nat × Nat => m.check y p.1 p.2.1 p.2.2) := by
  unfold check
  apply P.conj
  · apply P.all P.self.snd.snd.range
    exact ((lengthP P.self.fst.snd.fst |>.minus
      (m.askP.comp (m.runP.comp ((P.self.fst.fst.mk P.self.fst.snd.fst).mk P.self.snd))))
        |>.test (P.const 0)).neg
  · exact (m.outP.comp (m.runP.comp ((P.self.fst.mk P.self.snd.fst).mk
      P.self.snd.snd))).test (P.const _)

theorem check_iff (B : Pred) (y x : Nat) :
    m.gives B x y ↔ ∃ k t, m.check y x (prefixOf B k) t = true := by
  simp only [check,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,length_prefix,
    Nat.sub_eq_zero_iff_le,Nat.not_le]
  constructor
  · rintro ⟨t,c⟩
    obtain ⟨k,a⟩ : ∃ k, ∀ i, i < t → m.ask (m.run (oracle B) x i) < k := by
      let n := fun i => m.ask (m.run (oracle B) x i)
      obtain ⟨k,v⟩ := uniform (q := fun i s => n i < s) t
        (fun i _ => ⟨n i+1,fun _ u => u⟩)
      exact ⟨k,v k (Nat.le_refl _)⟩
    have eq (i) (d : i ≤ t) :
        m.run (oracle B) x i = m.run (lookup (prefixOf B k)) x i :=
      m.same (fun j r => (lookup_prefix (a j (by omega))).symm)
    exact ⟨k,t,fun i r => by rw [← eq i (by omega)]; exact a i r,
      by rwa [← eq t (Nat.le_refl _)]⟩
  · rintro ⟨k,t,r,d⟩
    have eq : m.run (lookup (prefixOf B k)) x t = m.run (oracle B) x t :=
      m.same fun i v => lookup_prefix (r i v)
    exact ⟨t,by rwa [← eq]⟩

theorem enumerable (B : Pred) (y : Nat) : CE B (fun x => m.gives B x y) :=
  ⟨_,m.checkP y,m.check_iff B y⟩

/-- Query the next bit, append the answer and inspect the resulting prefix. -/
def scanner (out : Nat × List Nat → Nat) (h : P out) : Machine where
  start x := code (x,([] : List Nat))
  ask u := (read (R u) : List Nat).length
  step p := pair (L p.1) (code ((read (R p.1) : List Nat) ++ [p.2]))
  out u := code (out (read u))
  startP := (P.self.mk (P.const ([] : List Nat))).encode
  askP := lengthP P.self.rightN.decode
  stepP := P.self.fst.leftN.pairing
    (P.self.fst.rightN.decode.append (P.self.snd.cons (P.const []))).encode
  outP := (h.comp P.self.decode).encode

theorem scanner_run {o : Nat × List Nat → Nat} (p : P o) (B : Pred) (x s : Nat) :
    (scanner o p).run (oracle B) x s = code (x,prefixOf B s) := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [run,ih]
    simp only [scanner,codePair,codeNat,left,right,recover,length_prefix]
    simp [prefixOf,List.range_succ,oracle]

theorem scanner_gives {o : Nat × List Nat → Nat} (p : P o) (B : Pred) (x y : Nat) :
    (scanner o p).gives B x y ↔ ∃ s, o (x,prefixOf B s) = y := by
  unfold gives
  simp only [scanner_run]
  change (∃ t, code (o (read (code (x,prefixOf B t)))) = y) ↔ _
  simp only [recover,codeNat]

end Machine

def Adaptive (A B : Pred) := ∃ m : Machine, m.Decides B A

theorem adaptive_iff {A B : Pred} : Adaptive A B ↔ Reduces A B := by
  constructor
  · rintro ⟨m,a,b⟩
    exact ⟨ce_iff.mpr ((ce_iff.mp (m.enumerable B 1)).congr fun x => (a x).symm),
      ce_iff.mpr ((ce_iff.mp (m.enumerable B 2)).congr fun x => (b x).symm)⟩
  · rintro ⟨u,v⟩
    obtain ⟨f,p,a,b⟩ := ce_iff.mp u
    obtain ⟨g,q,c,d⟩ := ce_iff.mp v
    let o := fun z => if f z then 1 else if g z then 2 else 0
    have r : P o := p.select (P.const _) (q.select (P.const _) (P.const _))
    refine ⟨Machine.scanner o r,fun x => ?_,fun x => ?_⟩
    · rw [Machine.scanner_gives]
      constructor
      · intro h
        obtain ⟨k,w⟩ := b x h
        exact ⟨k,by simp [o,w k (Nat.le_refl _)]⟩
      · rintro ⟨k,w⟩
        by_cases y : f (x,prefixOf B k) = true
        · exact a x k y
        · cases z : g (x,prefixOf B k) <;> simp [o,y,z] at w
    · rw [Machine.scanner_gives]
      constructor
      · intro h
        obtain ⟨k,w⟩ := d x h
        have j := mt (a x k) h
        exact ⟨k,by simp [o,j,w k (Nat.le_refl _)]⟩
      · rintro ⟨k,w⟩
        by_cases y : g (x,prefixOf B k) = true
        · exact c x k y
        · cases z : f (x,prefixOf B k) <;> simp [o,y,z] at w

theorem search_iff {f : Nat × List Nat × Nat → Bool} {B : Pred} {x : Nat} :
    (∃ s, search f x (prefixOf B s) = true) ↔ ∃ k t, f (x,prefixOf B k,t) = true := by
  simp only [search,length_prefix,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]
  constructor
  · rintro ⟨_,k,h,t,_,v⟩
    exact ⟨k,t,by rwa [cut_prefix h] at v⟩
  · rintro ⟨k,t,v⟩
    exact ⟨max k t,k,Nat.le_max_left _ _,t,Nat.le_max_right _ _,
      by rwa [cut_prefix (Nat.le_max_left k t)]⟩

/-- One universal machine and one code per adaptive program work
simultaneously for every oracle. Output 1 designates a halt. -/
theorem jumpHalting :
    (∃ m : Machine, ∀ B x, jump B x ↔ m.gives B x 1) ∧
    ∀ m : Machine, ∃ e, ∀ B x, m.gives B x 1 ↔ jump B (pair e x) := by
  constructor
  · refine ⟨Machine.scanner _ (searchP universalP).encode,fun B x => ?_⟩
    rw [Machine.scanner_gives]
    simp only [codeBit,search_iff]
    simp [jump,universalTest,accept]
  · intro m
    obtain ⟨e,r⟩ := compile (searchP (m.checkP 1))
    refine ⟨e,fun B x => ?_⟩
    rw [m.check_iff, jump,left,right,← r B x]
    exact (search_iff (B := B) (x := x) (f := fun p => m.check 1 p.1 p.2.1 p.2.2)).symm

/-- Empty-oracle decisions are exactly the ordinary computable
characteristic functions of the existing Kleene development. -/
theorem groundDecision {A : Pred} :
    Adaptive A zero ↔ Computable (fun n => code (Degree.bit (A n))) := by
  rw [adaptive_iff]
  constructor
  · rintro ⟨h,d⟩
    obtain ⟨f,u,a⟩ := ground h
    obtain ⟨g,v,b⟩ := ground d
    let r := fun n : Nat =>
      (decide (L (R n) = 1) && f (L n,R (R n))) ||
      (decide (L (R n) = 0) && g (L n,R (R n)))
    have p : P r := by
      exact ((P.self.rightN.leftN.test (P.const 1)).conj
        (u.comp (P.self.leftN.mk P.self.rightN.rightN))).disj
        ((P.self.rightN.leftN.test (P.const 0)).conj
         (v.comp (P.self.leftN.mk P.self.rightN.rightN)))
    refine ⟨_,p.encode.num,fun x y => ?_⟩
    have m : (∃ i, g (x,i) = true) ↔ ¬ A x := (b x).symm
    simp only [r,codeBit,left,right,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
      exists_or,exists_and_left,← a,m]
    by_cases w : A x
    · rw [(Degree.bit_true _).mpr w]
      simp [w,show code true = 1 from rfl,eq_comm]
    · rw [(Degree.bit_false _).mpr w]
      simp [w,show code false = 0 from rfl,eq_comm]
  · rintro ⟨f,h,d⟩
    have sel (y : Nat) : CE zero (fun x => code (Degree.bit (A x)) = y) := by
      refine ⟨fun p => decide (f (pair p.1 (pair y p.2.2)) = 1),?_,?_⟩
      · exact ((P.ofPR h).comp (P.self.fst.pairing
          ((P.const y).pairing P.self.snd.snd))).test (P.const 1)
      · intro x; simp [d]
    exact ⟨by simpa only [codeBit,Degree.bit_true] using sel 1,
      by change CE zero (fun x => ¬ A x); simpa only [codeNot,Degree.bit_false] using sel 0⟩

end TLCA18.Oracle
