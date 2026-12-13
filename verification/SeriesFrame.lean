import SeriesCodes

/-! Only unrestricted paths are inspected by X. A frame records a
search bound as a clock. Reduction can increase the bound. -/
namespace TLCA18.Series
open Interaction T Index Complexity

def appeared (w : System) (p q : T) (k : Nat) :=
  (List.range (k+1)).any fun n => acceptsPath w allow p q (read n)

def framed (w : System) : T → Bool
  | .app (.app (.app (.app (.var _) (.var _)) c) p) q =>
    decide (c = clock (ticks c)) && appeared w p q (ticks c)
  | _ => false

def shape (w : System) (z : T) :=
  splitT z (fun _ => false) (fun _ => false) fun z q =>
  splitT z (fun _ => false) (fun _ => false) fun z p =>
  splitT z (fun _ => false) (fun _ => false) fun z c =>
  splitT z (fun _ => false) (fun _ => false) fun a b =>
  splitT a (fun _ =>
    splitT b (fun _ => decide (c = clock (ticks c)) && appeared w p q (ticks c))
      (fun _ => false) (fun _ _ => false)) (fun _ => false) (fun _ _ => false)

theorem framed_eq (w : System) : framed w = shape w := by
  funext z
  cases z with
  | app u _ =>
    cases u with
    | app u _ =>
      cases u with
      | app u _ =>
        cases u with
        | app a b => cases a <;> cases b <;> rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem framedP (w : System) : P (framed w) := by
  have s {α : Type} [Enc α] {p q : α → T} {n : α → Nat} (x : P p) (y : P q) (k : P n) :
      P (fun z => appeared w (p z) (q z) (n z)) := by
    apply P.any (k.plus (P.const 1)).range
    exact (unrestrictedP w).comp ((x.comp P.self.fst).mk ((y.comp P.self.fst).mk P.self.snd.decode))
  rw [framed_eq]
  unfold shape
  numeric [P.clockN,P.ticksN,s]

open Degree

def parameter (w : System) (p : T) := p = ident ∨ framed w p = true
def decideX (w : System) (p : T) := decide (p = ident) || framed w p
abbrev AnswerX (w : System) := SA (parameter w)
abbrev EqX (w : System) := NamedEquiv (AnswerX w)

theorem decideXP (w : System) : P (decideX w) :=
  (P.self.test (P.const ident)).disj (framedP w)

theorem decideX_spec (w p) : decideX w p = true ↔ parameter w p := by
  simp [decideX,parameter]

variable {w : System} {n i j k : Nat} {p q r t u v : T}

theorem inspectX (h : parameter w t) :
    t = ident ∨ ∃ i j k p q, t = Levels.frame i j k p q ∧ Route w allow p q := by
  rcases h with h|h
  · exact .inl h
  right
  unfold framed at h
  split at h
  · rename_i i j c p q
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨_,_,v⟩ := List.any_eq_true.mp b
    exact ⟨i,j,ticks c,p,q,by rw [Levels.frame,← of_decide_eq_true a],_,v⟩
  · contradiction

theorem frameX : Reaches (parameter w) (Levels.frame i j k p q) ↔ Route w allow p q := by
  constructor
  · rintro ⟨_,r,h⟩
    obtain ⟨_,_,_,rfl,x,y⟩ := Levels.reduce r
    rcases inspectX h with bad|⟨_,_,_,_,_,eq,d⟩
    · cases bad
    simp only [Levels.frame,T.app.injEq] at eq
    rcases eq with ⟨⟨_,rfl⟩,rfl⟩
    exact (Route.beta x).1.trans (d.trans (Route.beta y).2)
  · rintro ⟨l,d⟩
    have r := advance (Nat.le_max_left k (code l))
    refine ⟨_,((r.right (T.var i ⬝ T.var j)).left p).left q,.inr ?_⟩
    simp only [framed,readTicks,appeared,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
    exact ⟨trivial,code l,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_max_right _ _)),by simpa⟩

theorem returnsX (w) : Classification.Returns (parameter w) := by
  intro p q h d
  rcases inspectX h with rfl|⟨_,_,_,_,_,rfl,g⟩
  · have e : q = Interaction.ident := (show Normal Interaction.ident from .lam (.var 0)).rigid d
    exact ⟨_,e ▸ .refl,.inl rfl⟩
  obtain ⟨_,_,_,rfl,x,y⟩ := Levels.reduce d
  exact frameX.mpr ((Route.beta x).2.trans (g.trans (Route.beta y).1))

theorem betaX (d : Red p q) : AnswerX w p ↔ AnswerX w q :=
  Classification.Returns.stable (returnsX w) d

theorem passX (l : Link w.m i j p q) (h : parameter w p) : Reaches (parameter w) q := by
  rcases inspectX h with rfl|⟨_,_,_,_,_,rfl,d⟩
  · exact ⟨q,.refl,.inl (l.rigid (show Normal Interaction.ident from .lam (.var 0)))⟩
  obtain ⟨_,_,rfl,s,b⟩ := l.parts ⟨_,.refl,.inl (.app (.app (.app (.app (.var _)))))⟩
  obtain ⟨_,_,rfl,s,u⟩ := s.parts ⟨_,.refl,.inl (.app (.app (.app (.var _))))⟩
  obtain ⟨_,_,rfl,s,c⟩ := s.parts ⟨_,.refl,.inl (.app (.app (.var _)))⟩
  rw [c.clock,s.rigid (.app (.var _) (.var _) (.var _))]
  exact frameX.mpr ((plain u.connected.symm).trans (d.trans (plain b.connected)))

theorem forced (h : EqX w p q) : Route w allow p q := by
  have y := (named_equiv (.active (parameter w))).mp h
  let tag := T.var 0 ⬝ T.var 0 ⬝ clock 0 ⬝ p
  have r := y (Context.right loop (.right tag .hole))
  change SA (parameter w) (loop ⬝ (tag ⬝ p.ren id)) ↔
    SA (parameter w) (loop ⬝ (tag ⬝ q.ren id)) at r
  rw [ren_id,ren_id,channel,channel] at r
  exact (frameX (i := 0) (j := 0) (k := 0)).mp (r.mp
    ((frameX (i := 0) (j := 0) (k := 0)).mpr (Route.refl p)))

end TLCA18.Series
