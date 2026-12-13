import TermFolds

/-! Assemble the very same syntax enumerations, derivations and finite
stage predicate as in the diagonal. No running a quoted term. -/
namespace TLCA18.Realizer
open Interaction T Diagonal

theorem Real.pool : Real terms := by
  apply Real.natRec _ (fun n l => T.var n :: (l ++ l.map T.lam ++
    l.flatMap fun p => l.map (p ⬝ ·))) [] rfl (fun _ => rfl)
  · assemble [Real.varCode,Real.cons,Real.append,Real.map,Real.lamCode,Real.flatMap,Real.appCode]
  · exact Real.nil

theorem Real.pairs : Real Diagonal.pairs := by
  unfold Diagonal.pairs
  assemble [Real.pool,Real.flatMap,Real.map]

theorem Real.blocks : Real Diagonal.lists := by
  apply Real.natRec _ (fun n l => l ++ (Diagonal.pairs n).flatMap
    fun e => l.map (e :: ·)) [[]] rfl (fun _ => rfl)
  · assemble [Real.pairs,Real.flatMap,Real.map,Real.append,Real.cons]
  · exact (Real.cons.ap Real.nil).ap Real.nil

theorem Real.pack : Real Coding.pack := by
  have e : Coding.pack = fun F => Realizer.foldL F
      (fun x y => Coding.pair (Coding.pair (Coding.number x.1) (Coding.number x.2)) y + 1) 0 := by
    funext F
    induction F with
    | nil => rfl
    | cons a l ih => cases a; simp [Coding.pack,Realizer.foldL] at ih ⊢; rw [ih]
  rw [e]
  assemble [Real.foldL,Real.pairing,Real.number,Real.plus,Real.num 0,Real.num 1]

theorem Real.code : Real Coding.code := by
  unfold Coding.code
  assemble [Real.pairing,Real.number,Real.pack]

theorem Real.quoted : Real Coding.quoteData := by
  have it : Real Coding.iter := by
    apply Real.natRec Coding.iter (fun _ p => .var 1 ⬝ p) (.var 0) rfl (fun _ => rfl)
    · assemble [Real.appCode,Real.varCode,Real.num 1]
    · exact Real.literal _
  unfold Coding.quoteData Coding.church
  assemble [Real.lamCode,Real.code]

theorem Real.generator : Real (run Coding.quoteData) := by
  change Real (fun (t : T) (l : Blocks) => t ⬝ Coding.quoteData t l)
  assemble [Real.appCode,Real.quoted]

def contains (e : Eqn) (l : Blocks) := decide (e ∈ l)

theorem Real.contains : Real Realizer.contains :=
  Real.mem (Real.prodEq Real.termEq Real.termEq)

theorem Real.beq : Real (fun a b : T => a == b) := by
  have e : (fun a b : T => a == b) = @equals T _ := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    simp [equals]
  rw [e]
  exact Real.termEq

def transitive (h : Blocks) :=
  h.flatMap fun a => (h.filter fun c => a.2 == c.1).map fun c => (a.1,c.2)

theorem Real.transitive : Real Realizer.transitive := by
  unfold Realizer.transitive
  assemble [Real.flatMap,Real.filter,Real.map,Real.beq]

def axiomsFor (b : Diagonal.Code) (e : Eqn) (n : Nat) :=
  ((Diagonal.lists n).filter fun l => contains e l).map (fun l => (loop ⬝ zero,loop ⬝ b l))

theorem Real.axiomsFor : Real Realizer.axiomsFor := by
  unfold Realizer.axiomsFor
  assemble [Real.blocks,Real.filter,Real.map,Real.contains,Real.literal loop,
    Real.literal zero,Real.appCode]

def rules (b : Diagonal.Code) (e : Eqn) (n : Nat) (h : Blocks) :=
  h ++
    (terms n).map (fun a => (a,a)) ++
    (terms n).flatMap (fun a => (Upper.next a).map (a, ·)) ++
    h.map (fun x => (x.2,x.1)) ++
    transitive h ++
    h.map (fun a => (T.lam a.1,T.lam a.2)) ++
    h.flatMap (fun a => h.map (fun c => (a.1 ⬝ c.1,a.2 ⬝ c.2))) ++
    axiomsFor b e n ++
    select (contains e h) (Diagonal.pairs n) []

set_option maxHeartbeats 900000 in
theorem Real.rules : Real Realizer.rules := by
  unfold Realizer.rules
  assemble [Real.append,Real.map,Real.flatMap,Real.pool,Real.next,Real.transitive,
    Real.lamCode,Real.appCode,Real.axiomsFor,Real.contains,Real.select,Real.pairs,Real.nil]

theorem Real.facts : Real Diagonal.facts := by
  have h : Real (fun n b e => Diagonal.facts b e n) := by
    apply Real.natRec _ (fun n f b e => Realizer.rules b e n (f b e)) (fun _ _ => []) rfl
    · intro n
      funext b e
      simp only [Diagonal.facts,Realizer.rules,Realizer.select,Realizer.contains,decide_eq_true_eq]
      rfl
    · assemble [Real.rules]
    · assemble [Real.nil]
  exact (show Real (fun (g : Nat → Diagonal.Code → Eqn → Blocks) b e n => g n b e) from
    by assemble []).ap h

theorem Real.trigger : Real Diagonal.trigger := by
  change Real (fun b l n => List.any l (fun e => Realizer.contains e (Diagonal.facts b e n)))
  assemble [Real.contains,Real.facts,Real.any]

theorem Real.search : Real Coding.search := by
  change Real (fun (x k : Nat) => (terms k).any fun t => (Diagonal.lists k).any fun F =>
    equals (Coding.code t F) x && (List.range (k+1)).any (Diagonal.trigger (run Coding.quoteData t) F))
  assemble [Real.pool,Real.any,Real.blocks,Real.natEq,Real.code,Real.and,Real.range,Real.plus,
    Real.num 1,Real.trigger,Real.generator]

end TLCA18.Realizer
