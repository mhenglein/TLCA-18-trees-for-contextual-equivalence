import OracleHierarchy
import OracleMachine

/-! A finite certificate and one residual Π₂ question. The certificate
is found before any queries about its payloads. If it does not exist,
the input is rejected. -/
namespace TLCA18.Oracle
open Index

variable {B S E Q : Pred}

/-- On a fixed finite list of oracle replies, test the encoded question. -/
theorem finiteRead {α : Type} [Enc α] (h : Reduces S B) (d : Reduces Q B)
    {size : α → Nat} (a : P size) {addr : α × List Nat → Nat} (p : P addr) :
    Semi B (fun x => Q (addr (x,prefixOf S (size x)))) := by
  let l := fun z : α × Nat => (read z.2 : List Nat)
  have v : P l := P.self.snd.decode
  have exactLength := (lengthP v).test (a.comp P.self.fst)
  have u := (((answers h).comp v).and (basic exactLength)).and
    ((ce_iff.mp d.1).comp (p.comp (P.self.fst.mk v)))
  apply (project (q := fun x t =>
    ((read t : List Nat) = prefixOf S (read t : List Nat).length ∧
      decide ((read t : List Nat).length = size x) = true) ∧
        Q (addr (x,read t))) u).congr
  intro x
  constructor
  · rintro ⟨i,⟨e,b⟩,r⟩
    rw [of_decide_eq_true b] at e
    rwa [e] at r
  · intro r
    exact ⟨code (prefixOf S (size x)),by simp [r]⟩

theorem existsTest {f : Nat × Nat → Bool} (h : P f) :
    Reduces (fun x => ∃ i, f (x,i) = true) second :=
  ((ce_iff (B := jump zero)).mpr (project (q := fun x i => f (x,i) = true)
    (basic h))).leJump

/-- Only agreement forces a certificate. Any valid certificate works
for either answer. The oracle may be stronger than the second jump. -/
theorem viaPath (base : Reduces second B) (data : Reduces S B)
    {valid : Nat × Nat → Bool} (v : P valid)
    {bound : Nat × Nat → Nat} (l : P bound)
    {addr : (Nat × Nat) × List Nat → Nat} (f : P addr) (q : Pi₂ Q)
    (get : ∀ n, E n → ∃ t, valid (n,t) = true)
    (test : ∀ n t, valid (n,t) = true →
      (E n ↔ Q (addr ((n,t),prefixOf S (bound (n,t)))))) :
    Reduces E B := by
  let claim := fun z : Nat × Nat => Q (addr (z,prefixOf S (bound z)))
  have yes : Semi B claim := finiteRead data ((piTwo q).trans base) l f
  have no : Semi B (fun z => ¬ claim z) := finiteRead data ((piTwo q).trans base).flip l f
  have anyPath := (existsTest v).trans base
  constructor
  · apply ce_iff.mpr
    apply (project (q := fun n t => valid (n,t) = true ∧ claim (n,t))
      ((basic v).and yes)).congr
    intro n
    constructor
    · rintro ⟨t,a,b⟩; exact (test n t a).mpr b
    · intro h
      obtain ⟨t,a⟩ := get n h
      exact ⟨t,a,(test n t a).mp h⟩
  · apply ce_iff.mpr
    apply ((ce_iff.mp anyPath.2).or (project
      (q := fun n t => valid (n,t) = true ∧ ¬ claim (n,t)) ((basic v).and no))).congr
    intro n
    constructor
    · rintro (u|⟨t,a,b⟩) d
      · exact u (get n d)
      · exact b ((test n t a).mp d)
    · intro d
      by_cases x : ∃ t, valid (n,t) = true
      · obtain ⟨t,a⟩ := x
        exact .inr ⟨t,a,fun e => d ((test n t a).mpr e)⟩
      · exact .inl x

end TLCA18.Oracle
