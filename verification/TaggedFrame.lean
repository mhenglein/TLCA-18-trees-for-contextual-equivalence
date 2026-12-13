import TaggedRoute

/-! The parameter accepts every numeral, including identity. A frame records a
search bound as a clock. Reduction can increase the bound. -/
namespace TLCA18.Tagged
open Interaction T Index Complexity Degree

def appeared (w : Bank) (p q : T) (k : Nat) :=
  (List.range (k+1)).any fun n => cert w p q (read n)

def framed (w : Bank) : T → Bool
  | .app (.app (.app (.app (.var _) (.var _)) c) p) q =>
    decide (c = clock (ticks c)) && appeared w p q (ticks c)
  | _ => false

def shape (w : Bank) (z : T) :=
  splitT z (fun _ => false) (fun _ => false) fun z q =>
  splitT z (fun _ => false) (fun _ => false) fun z p =>
  splitT z (fun _ => false) (fun _ => false) fun z c =>
  splitT z (fun _ => false) (fun _ => false) fun a b =>
  splitT a (fun _ =>
    splitT b (fun _ => decide (c = clock (ticks c)) && appeared w p q (ticks c))
      (fun _ => false) (fun _ _ => false)) (fun _ => false) (fun _ _ => false)

theorem framed_eq (w : Bank) : framed w = shape w := by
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

theorem framedP (w : Bank) : P (framed w) := by
  have s {α : Type} [Enc α] {p q : α → T} {n : α → Nat} (x : P p) (y : P q) (k : P n) :
      P (fun z => appeared w (p z) (q z) (n z)) := by
    apply P.any (k.plus (P.const 1)).range
    exact (certP w).comp ((x.comp P.self.fst).mk ((y.comp P.self.fst).mk P.self.snd.decode))
  rw [framed_eq]
  unfold shape
  numeric [P.clockN,P.ticksN,s]


def parameter (w : Bank) (p : T) := (∃ n, p = Labels.numeral n) ∨ framed w p = true
def decideX (w : Bank) (p : T) := decide (p = Labels.numeral (Labels.index p)) || framed w p
abbrev AnswerX (w : Bank) := SA (parameter w)
abbrev EqX (w : Bank) := NamedEquiv (AnswerX w)

theorem decideXP (w : Bank) : P (decideX w) :=
  (P.self.test P.self.indexN.numeral).disj (framedP w)

theorem decideX_spec (w p) : decideX w p = true ↔ parameter w p := by
  simp only [decideX,parameter,Bool.or_eq_true,decide_eq_true_eq]
  exact or_congr ⟨fun e => ⟨_,e⟩,by rintro ⟨i,rfl⟩; rw [Labels.readIndex]⟩ Iff.rfl

theorem number (w n) : parameter w (Labels.numeral n) := .inl ⟨n,rfl⟩

theorem identity (w) : parameter w ident := number w 0

variable {w : Bank} {n i j k : Nat} {p q r t u v : T}

theorem inspectX (h : parameter w t) :
    (∃ n, t = Labels.numeral n) ∨ ∃ i j k p q, t = Levels.frame i j k p q ∧ Across w p q := by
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

theorem frameX : Reaches (parameter w) (Levels.frame i j k p q) ↔ Across w p q := by
  constructor
  · rintro ⟨_,r,h⟩
    obtain ⟨_,_,_,rfl,x,y⟩ := Levels.reduce r
    rcases inspectX h with ⟨n,bad⟩|⟨_,_,_,_,_,eq,d⟩
    · cases n <;> cases bad
    simp only [Levels.frame,T.app.injEq] at eq
    rcases eq with ⟨⟨_,rfl⟩,rfl⟩
    exact (Across.beta x).1.trans (d.trans (Across.beta y).2)
  · rintro ⟨l,d⟩
    have r := advance (Nat.le_max_left k (code l))
    refine ⟨_,((r.right (T.var i ⬝ T.var j)).left p).left q,.inr ?_⟩
    simp only [framed,readTicks,appeared,Bool.and_eq_true,decide_eq_true_eq,List.any_eq_true]
    exact ⟨trivial,code l,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_max_right _ _)),by simpa⟩

theorem returnsX (w) : Classification.Returns (parameter w) := by
  intro p q h d
  rcases inspectX h with ⟨n,rfl⟩|⟨_,_,_,_,_,rfl,g⟩
  · have e := (Labels.numeralNormal n).rigid d
    exact ⟨_,e ▸ .refl,number w n⟩
  obtain ⟨_,_,_,rfl,x,y⟩ := Levels.reduce d
  exact frameX.mpr ((Across.beta x).2.trans (g.trans (Across.beta y).1))

theorem betaX (d : Red p q) : AnswerX w p ↔ AnswerX w q :=
  Classification.Returns.stable (returnsX w) d

theorem passX (g : R i = R j) (l : Link w i j p q) (h : parameter w p) : Reaches (parameter w) q := by
  rcases inspectX h with ⟨n,rfl⟩|⟨_,_,_,_,_,rfl,d⟩
  · exact ⟨q,.refl,.inl ⟨n,l.rigid (Labels.numeralNormal n)⟩⟩
  obtain ⟨_,_,rfl,s,b⟩ := l.parts ⟨_,.refl,.inl (.app (.app (.app (.app (.var _)))))⟩
  obtain ⟨_,_,rfl,s,u⟩ := s.parts ⟨_,.refl,.inl (.app (.app (.app (.var _))))⟩
  obtain ⟨_,_,rfl,s,c⟩ := s.parts ⟨_,.refl,.inl (.app (.app (.var _)))⟩
  rw [c.clock,s.rigid (.app (.var _) (.var _) (.var _))]
  exact frameX.mpr ((linkRoute g u).symm.trans (d.trans (linkRoute g b)))

theorem forced (h : EqX w p q) : Across w p q := by
  have y := (named_equiv (.active (parameter w))).mp h
  let tag := T.var 0 ⬝ T.var 0 ⬝ clock 0 ⬝ p
  have r := y (Context.right loop (.right tag .hole))
  change SA (parameter w) (loop ⬝ (tag ⬝ p.ren id)) ↔
    SA (parameter w) (loop ⬝ (tag ⬝ q.ren id)) at r
  rw [ren_id,ren_id,channel,channel] at r
  exact (frameX (i := 0) (j := 0) (k := 0)).mp (r.mp
    ((frameX (i := 0) (j := 0) (k := 0)).mpr (Across.refl p)))

end TLCA18.Tagged
