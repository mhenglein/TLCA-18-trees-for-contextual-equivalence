import SeriesParity

/-! Search with two kinds of information. A primitive recursive
checker suffices to rule out raw certificates. An oracle supplies
the suffix decisions on the chosen path and then the cell bits.
The final second-jump query contains neither oracle. -/
namespace TLCA18.Series
open Interaction T Index Degree Oracle

def test (w : System) (x i j : Nat) :=
  decide (count w (read (L x)) (read (R x)) (L i) (max (R i) j) = 0)

def question (w : System) (x : Nat) := Complexity.Total (test w x)

theorem questionTwo (w : System) : Pi₂ (question w) := by
  refine normal₂.mpr ⟨test w,?_,fun _ => Iff.rfl⟩
  exact ((countP w).comp (P.self.fst.leftN.decode.mk (P.self.fst.rightN.decode.mk
    (P.self.snd.fst.leftN.mk (P.self.snd.fst.rightN.maxN P.self.snd.snd))))).test (P.const 0)

theorem test_iff {w : System} {g : Gate} (hG : Safe w g) {p q : T} {l : Path}
    (h : acceptsPath w g p q l = true) :
    EqX w p q ↔ question w (code (l,prefixOf (cellBits w) (PathOracle.bound l))) := by
  have u : EqX w p q ↔ ∀ c, equalAt w p q c :=
    (named_equiv (.active (parameter w))).trans Ber.encodedContexts
  rw [u]
  simp only [question,Complexity.Total,test,codePair,left,right,Index.recover,
    decide_eq_true_eq]
  have z (c) := limit hG h (Nat.le_refl _) c
  constructor
  · intro v i
    obtain ⟨t,y⟩ := z (L i)
    refine ⟨t,?_⟩
    rw [y _ (Nat.le_max_right _ _),(bit_false _).mpr (fun d => d (v _))]
    rfl
  · intro a c
    obtain ⟨t,y⟩ := z c
    obtain ⟨s,b⟩ := a (pair c t)
    rw [left,right,y _ (Nat.le_max_left _ _)] at b
    exact Classical.byContradiction ((bit_false _).mp ((codeNot _).mp b))

def pathTest (w : System) (g : Gate) (z : Nat × Nat) :=
  acceptsPath w g (read (L z.1)) (read (R z.1)) (read z.2)

def size (z : Nat × Nat) := PathOracle.bound (read z.2)

theorem sizeP : P size := PathOracle.boundP.comp P.self.snd.decode

theorem semiTest {B S : Pred} (w : System) (r : Reduces S B) :
    Semi B (fun z => pathTest w (answersAt S) z = true) := by
  let l := fun z : (Nat × Nat) × Nat => (read z.2 : List Nat)
  have v : P l := P.self.snd.decode
  have u := (((answers r).comp v).and (basic ((lengthP v).test
    (sizeP.comp P.self.fst)))).and (basic
      (pathP w (g := fun z => permit (l z)) P.self.fst.fst.leftN.decode
        P.self.fst.fst.rightN.decode P.self.fst.snd.decode
        ((lookupP (v.comp P.self.fst) P.self.snd).test (P.const 1))))
  apply (project (q := fun z t =>
    ((read t : List Nat) = prefixOf S (read t : List Nat).length ∧
      decide ((read t : List Nat).length = size z) = true) ∧
        pathTest w (permit (read t)) z = true) u).congr
  intro z
  have h : pathTest w (permit (prefixOf S (size z))) z = true ↔
      pathTest w (answersAt S) z = true := truncated (Nat.le_refl _)
  constructor
  · rintro ⟨t,⟨e,x⟩,a⟩
    rw [of_decide_eq_true x] at e
    rw [e] at a
    exact h.mp a
  · intro d
    exact ⟨code (prefixOf S (size z)),by simp [h.mpr d]⟩

def Refines (w : System) (g : Gate) :=
  ∀ {p q}, Route w allow p q → Route w g p q

theorem upper {B S : Pred} (w : System) (base : Reduces second B)
    (data : Reduces (cellBits w) B) (dec : Reduces S B)
    (safe : Safe w (answersAt S)) (refinePath : Refines w (answersAt S)) :
    Reduces (Ber.AtPair (EqX w)) B := by
  let raw := pathTest w allow
  let cert := pathTest w (answersAt S)
  have a : P raw := (unrestrictedP w).comp (P.self.fst.leftN.decode.mk
    (P.self.fst.rightN.decode.mk P.self.snd.decode))
  have anyPath := (existsTest a).trans base
  have sem := semiTest w dec
  let addr := fun z : (Nat × Nat) × List Nat => code ((read z.1.2 : Path),z.2)
  have ask : P addr := (P.self.fst.snd.decode.mk P.self.snd).encode
  let claim := fun z : Nat × Nat => question w (addr (z,prefixOf (cellBits w) (size z)))
  have yes : Semi B claim := finiteRead data ((piTwo (questionTwo w)).trans base) sizeP ask
  have no : Semi B (fun z => ¬ claim z) :=
    finiteRead data ((piTwo (questionTwo w)).trans base).flip sizeP ask
  have get (n) (h : Ber.AtPair (EqX w) n) : ∃ t, raw (n,t) = true := by
    obtain ⟨l,d⟩ := forced h
    exact ⟨code l,by simpa [raw,pathTest] using d⟩
  have find (n) (d : ∃ t, raw (n,t) = true) : ∃ t, cert (n,t) = true := by
    obtain ⟨t,k⟩ := d
    obtain ⟨l,x⟩ := refinePath (p := read (L n)) (q := read (R n)) ⟨read t,k⟩
    exact ⟨code l,by simpa [cert,pathTest] using x⟩
  have exactTest (n t) (h : cert (n,t) = true) :
      Ber.AtPair (EqX w) n ↔ claim (n,t) := test_iff safe h
  constructor
  · apply ce_iff.mpr
    apply (project (q := fun n t => cert (n,t) = true ∧ claim (n,t)) (sem.and yes)).congr
    intro n
    constructor
    · rintro ⟨t,c,d⟩; exact (exactTest n t c).mpr d
    · intro h
      obtain ⟨t,c⟩ := find n (get n h)
      exact ⟨t,c,(exactTest n t c).mp h⟩
  · apply ce_iff.mpr
    apply ((ce_iff.mp anyPath.2).or (project
      (q := fun n t => cert (n,t) = true ∧ ¬ claim (n,t)) (sem.and no))).congr
    intro n
    constructor
    · rintro (u|⟨t,c,d⟩) h
      · exact u (get n h)
      · exact d ((exactTest n t c).mp h)
    · intro h
      by_cases x : ∃ t, raw (n,t) = true
      · obtain ⟨t,c⟩ := find n x
        exact .inr ⟨t,c,fun d => h ((exactTest n t c).mpr d)⟩
      · exact .inl x

theorem transferred (w : System) : Problem (decideX w) = Ber.AtPair (EqX w) := by
  have e : (fun t => decideX w t = true) = parameter w :=
    funext fun t => propext (decideX_spec w t)
  unfold Problem Spectrum.relation
  rw [e]

end TLCA18.Series
