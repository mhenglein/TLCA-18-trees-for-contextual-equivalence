import TopSync

/-! A Π₄ matrix and its sequence of positive target depths. Finite
lower limit means a recurring depth with no smaller late values. -/
namespace TLCA18.Ber
open Index Levels

abbrev Matrix₄ := Nat → Nat → Input
abbrev Five := Nat × Four
def TablePR (f : Matrix₄) :=
  P (fun z : Five => f z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
def accepts (f : Matrix₄) (e : Nat) :=
  ∀ i, ∃ j, ∀ k, ∃ l, f e i j k l = true

def Pi₄ (S : Nat → Prop) :=
  ∃ f : Matrix₄, Computable (fun n => code (f (L n) (L (R n)) (L (R (R n)))
    (L (R (R (R n)))) (R (R (R (R n)))))) ∧ ∀ e, S e ↔ accepts f e

def Complete₄ (S : Nat → Prop) := Pi₄ S ∧ ∀ U, Pi₄ U → ManyOne U S

theorem normal₄ {S : Nat → Prop} : Pi₄ S ↔
    ∃ f, TablePR f ∧ ∀ e, S e ↔ accepts f e := by
  constructor
  · rintro ⟨f,⟨r,a,g⟩,e⟩
    let test := fun x i j k u =>
      decide (r (pair (pair x (pair i (pair j (pair k (L u))))) (pair 1 (R u))) = 1)
    have d (x i j k l : Nat) : f x i j k l = true ↔
        ∃ t, r (pair (pair x (pair i (pair j (pair k l)))) (pair 1 t)) = 1 := by
      simpa only [left,right,codeBit] using g (pair x (pair i (pair j (pair k l)))) 1
    refine ⟨test,?_,fun x => (e x).trans ?_⟩
    · unfold TablePR test
      apply P.test _ (P.const 1)
      apply (P.ofPR a).comp
      numeric []
    · constructor
      · intro h i
        obtain ⟨j,p⟩ := h i
        refine ⟨j,fun k => ?_⟩
        obtain ⟨l,u⟩ := p k
        obtain ⟨t,b⟩ := (d _ _ _ _ _).mp u
        exact ⟨pair l t,by simp [test,b]⟩
      · intro h i
        obtain ⟨j,p⟩ := h i
        refine ⟨j,fun k => ?_⟩
        obtain ⟨u,v⟩ := p k
        exact ⟨L u,(d _ _ _ _ _).mpr ⟨R u,of_decide_eq_true v⟩⟩
  · rintro ⟨f,a,e⟩
    exact ⟨f,(P.unary a).computable,e⟩

def Often (P : Nat → Prop) := ∀ m, ∃ n, m ≤ n ∧ P n
def ReturnsTo (d : Nat → Nat) (b : Nat) := Often (fun n => d n = b)
def Low (d : Nat → Nat) := ∃ b, ReturnsTo d b

theorem eventually {P : Nat → Prop} (h : ¬ Often P) : ∃ m, ∀ n, m ≤ n → ¬ P n := by
  apply Classical.byContradiction
  exact fun d => h (fun m => Classical.byContradiction (fun k =>
    d ⟨m,fun n l a => k ⟨n,l,a⟩⟩))

variable {d : Nat → Nat}

theorem noLow (b : Nat) (h : ∀ i, i < b → ¬ ReturnsTo d i) :
    ∃ m, ∀ n, m ≤ n → b ≤ d n := by
  induction b with
  | zero => exact ⟨0,fun _ _ => Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨m,r⟩ := ih (fun i l => h i (by omega))
    obtain ⟨k,s⟩ := eventually (h b (by omega))
    refine ⟨max m k,fun n l => ?_⟩
    have a := r n (by omega)
    have z : d n ≠ b := s n (by omega)
    omega

theorem leastReturn (h : Low d) :
    ∃ b, ReturnsTo d b ∧ ∃ m, ∀ n, m ≤ n → b ≤ d n := by
  obtain ⟨b,u⟩ := h
  induction b using Nat.strongRecOn with
  | ind b ih =>
    by_cases e : ∃ i, i < b ∧ ReturnsTo d i
    · obtain ⟨i,l,g⟩ := e
      exact ih i l g
    · exact ⟨b,u,noLow b (fun i l g => e ⟨i,l,g⟩)⟩

def pulse (f : Input) (j n : Nat) := event (fun k l => !f j k l) n
def depth (f : Input) (n : Nat) :=
  if pulse f (L n) (R n) then L n + 1 else n + 1

theorem positive (f n) : 1 ≤ depth f n := by unfold depth; split <;> omega

theorem pulses (f : Input) (j) :
    Often (fun n => pulse f j n = true) ↔ ∀ k, ∃ l, f j k l = true := by
  have eq : Often (fun n => pulse f j n = true) ↔ ¬ Quiet (pulse f j) := by
    constructor
    · rintro h ⟨m,z⟩
      obtain ⟨_,l,t⟩ := h m
      exact Bool.false_ne_true ((z _ l).symm.trans t)
    · intro h m
      exact Classical.byContradiction fun a => h
        ⟨m,fun n l => Bool.eq_false_iff.mpr (fun t => a ⟨n,l,t⟩)⟩
  rw [eq]
  unfold pulse
  rw [quiet_iff]
  constructor
  · intro h k
    exact Classical.byContradiction fun a => h ⟨k,fun l => by
      rw [show f j k l = false from Bool.eq_false_iff.mpr (fun u => a ⟨l,u⟩)]; rfl⟩
  · rintro h ⟨k,z⟩
    obtain ⟨l,u⟩ := h k
    simpa [u] using z l

theorem depth_iff (f : Input) : Low (depth f) ↔ ∃ j, ∀ k, ∃ l, f j k l = true := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b-1,(pulses f _).mp (fun m => ?_)⟩
    obtain ⟨n,l,g⟩ := h (max b (pair (b-1) m))
    change depth f n = b at g
    unfold depth at g
    split at g
    next z =>
      have a : L n = b-1 := by omega
      have v : m ≤ R n := by
        have y := join n
        rw [a] at y
        have mon (x u v : Nat) (k : u < v) : pair x u < pair x v := by
          unfold pair
          have t : x+u < x+v := by omega
          have aux (i j : Nat) (s : i < j) : tri i < tri j := by
            induction j with
            | zero => omega
            | succ j ih =>
              rw [tri]
              by_cases e : i = j
              · subst i; omega
              · have := ih (by omega); omega
          have := aux _ _ t
          omega
        exact Nat.le_of_not_gt (fun r => by have := mon (b-1) _ _ r; omega)
      exact ⟨R n,v,by rwa [← a]⟩
    next => omega
  · rintro ⟨j,h⟩
    refine ⟨j+1,fun m => ?_⟩
    obtain ⟨n,l,r⟩ := (pulses f _).mpr h m
    exact ⟨pair j n,Nat.le_trans l (components j n).2,by simp [depth,r]⟩

theorem depthP {F : Matrix₄} (h : TablePR F) :
    P (fun z : Three => depth (F z.1 z.2.1) z.2.2) := by
  let f := fun e j k l => !(F (L e) (R e) j k l)
  have b : MatrixPR f :=
    P.neg (P.comp h (P.self.fst.leftN.mk (P.self.fst.rightN.mk P.self.snd)))
  have p := (eventP b).comp
    (show P (fun z : Three => (pair z.1 z.2.1,L z.2.2,R z.2.2)) by numeric [])
  simp only [f,left,right] at p
  unfold depth pulse
  exact p.select (P.self.snd.snd.leftN.plus (P.const 1)) (P.self.snd.snd.plus (P.const 1))

end TLCA18.Ber
