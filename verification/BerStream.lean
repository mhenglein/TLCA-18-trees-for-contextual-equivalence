import BerLaws
import BerRun

/-! A finite term for a stream of rows, and a single regular reference. -/
namespace TLCA18.Ber
open Interaction T Realizer Coding Index

def emit (g s : T) :=
  lam (lam (lam (.var 0 ⬝ (g ⬝ .var 1) ⬝ (.var 2 ⬝ .var 2 ⬝ (s ⬝ .var 1)))))

def stream (g s : T) (i : Nat) := emit g s ⬝ emit g s ⬝ tick s i

def repeatBody (p : T) := lam (lam (.var 0 ⬝ p ⬝ (.var 1 ⬝ .var 1)))
def constant (p : T) := repeatBody p ⬝ repeatBody p

def fixedRow := loop ⬝ ident
def reference := constant fixedRow

variable {g f s p : T}

theorem emitClosed (a : g.Closed) (b : s.Closed) : (emit g s).Closed := by
  have u := a.scoped 3
  have v := b.scoped 3
  simp [emit,Closed,Scoped,u,v]

theorem streamClosed (a : g.Closed) (b : s.Closed) (u : holds Nat.succ s) (i) :
    (stream g s i).Closed := ((emitClosed a b).app (emitClosed a b)).app (ticks b u i).1

theorem streamStep (a : g.Closed) (b : s.Closed) (u : holds Nat.succ s) (i) :
    Hs (stream g s i) (dual (g ⬝ tick s i) (stream g s (i+1))) := by
  have z := emitClosed a b
  have w := (ticks b u i).1
  refine .step (.left .root) (.step .root ?_)
  simp only [inst,T.sub,up,ext,T.ren,z.ren,z.sub,a.sub,b.sub,w.ren]
  exact .refl

theorem repeatClosed (a : p.Closed) : (repeatBody p).Closed := by
  have u := a.scoped 2
  simp [repeatBody,Closed,Scoped,u]

theorem constantClosed (a : p.Closed) : (constant p).Closed :=
  (repeatClosed a).app (repeatClosed a)

theorem constantStep (a : p.Closed) : Hs (constant p) (dual p (constant p)) := by
  have h := repeatClosed a
  refine .step .root ?_
  simp only [inst,T.sub,up,ext,h.ren,a.sub]
  exact .refl

theorem fixedClosed : fixedRow.Closed := loop_closed.app idClosed
theorem referenceClosed : reference.Closed := constantClosed fixedClosed

def gen (f s : T) := lam (row f s (.var 0))
def source (f s : T) (e : Nat) := stream (gen (f ⬝ church e) s) s 0

theorem genClosed (a : f.Closed) (b : s.Closed) : (gen f s).Closed :=
  let h := (engineClosed a b).scoped 1
  ⟨⟨⟨⟨h,h⟩,Nat.zero_lt_succ _⟩,(churchClosed 0).scoped 1⟩,idClosed.scoped 1⟩

theorem enterRow (a : f.Closed) (b : s.Closed) (x) :
    Hs (gen f s ⬝ x) (row f s x) := by
  refine .step .root ?_
  simp only [row,runAt,inst,sub_app,sub_var,ext,(engineClosed a b).sub,
    (churchClosed 0).sub,idClosed.sub]
  exact .refl

theorem churchP : P church := by
  have h : P (fun z : Nat × Nat => Coding.iter z.2) := by
    apply P.iter (u := fun _ : Nat => Coding.iter)
      (s := fun _ _ p => T.var 1 ⬝ p) (P.const _) _ (fun _ _ => rfl)
    numeric []
  exact (h.comp ((P.const 0).mk P.self)).lam.lam

theorem sourceP (f s : T) : P (source f s) := by
  have h := (P.const f).app churchP
  have a : P (fun e => engine (f ⬝ church e) s) := by
    unfold engine
    exact (((((h.app (P.const _)).app (P.const _)).app (P.const _)).app
      (P.const _)).lam.lam.lam)
  have k : P (fun e => gen (f ⬝ church e) s) :=
    ((((a.app a).app (P.const _)).app (P.const _)).app (P.const _)).lam
  have z : P (fun e => emit (gen (f ⬝ church e) s) s) :=
    (((P.const _).app (k.app (P.const _))).app (P.const _)).lam.lam.lam
  exact (z.app z).app (P.const _)

theorem rowSame {q} : Same q fixedRow → Top q :=
  fun h => ((h [] 1).mpr (.app .refl loop_root.noLam)).top

theorem replaceRoot {t q : T} (r : Root t) (d : Red q (t ⬝ ident)) : Same q fixedRow := by
  have h : Same t loop := fun w a =>
    ⟨fun e => (bottom.mp r w a e).elim,fun e => (bottom.mp loop_root w a e).elim⟩
  have z := (sameApp (u := ident) (v := ident) r.noLam loop_root.noLam).mpr
    ⟨h,fun _ _ => Iff.rfl⟩
  exact fun w a => (invariant d w a).trans (z w a)

variable {F : Nat → Levels.Input}

def signals (F : Nat → Levels.Input) (e i : Nat) := event (F e i)

theorem atRow (a : f.Closed) (d : holds (signals F) f) (b : s.Closed)
    (u : holds Nat.succ s) (e i) :
    let q := gen (f ⬝ church e) s ⬝ tick s i
    ((∃ j, ∀ k, F e i j k = true) → ∃ t, Root t ∧ Hs q (t ⬝ ident)) ∧
    (¬ (∃ j, ∀ k, F e i j k = true) → Root q) := by
  have c := a.app (churchClosed e)
  obtain ⟨k,h⟩ := ticks b u i
  have y := enterRow c b (tick s i)
  have z := dichotomy c (d (churchClosed e) (numeral e) k h) b u k
  constructor
  · intro m
    obtain ⟨_,r,j⟩ := z.1 (quiet_iff.mpr m)
    exact ⟨_,r,y.trans j⟩
  · exact fun m => (root_red y.red).mpr (z.2 (fun w => m (quiet_iff.mp w)))

theorem sourceSame (a : f.Closed) (d : holds (signals F) f) (b : s.Closed)
    (u : holds Nat.succ s) (e) :
    Same (source f s e) reference ↔ Levels.TrueRows (F e) := by
  have c := genClosed (a.app (churchClosed e)) b
  rw [source,reference,streamEq (P := fun i => gen (f ⬝ church e) s ⬝ tick s i)
    (fun i => (streamStep c b u i).red) (constantStep fixedClosed).red]
  constructor
  · intro m i
    exact Classical.byContradiction fun bad =>
      root_iff.mp ((atRow a d b u e i).2 bad) (rowSame (m i))
  · intro h i
    obtain ⟨_,r,j⟩ := (atRow a d b u e i).1 (h i)
    exact replaceRoot r j.red

end TLCA18.Ber
