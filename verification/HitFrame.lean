import SeriesResult
import TaggedControls

/-! Use the same path test as for the upper cone, with a constant
bank. Include every normal numeral as a possible permanent argument. -/
namespace TLCA18.Hits
open Interaction T Index Complexity Degree Series

def blank : Bank := ⟨fun _ => loop, P.const _, fun _ => loop_closed, fun _ => loop_root.noLam⟩

def parameter (w : System) (p : T) := (∃ n, p = Labels.numeral n) ∨ framed w p = true
def decideX (w : System) (p : T) := decide (p = Labels.numeral (Labels.index p)) || framed w p
abbrev AnswerX (w : System) := SA (parameter w)
abbrev EqX (w : System) := NamedEquiv (AnswerX w)

theorem decideXP (w : System) : P (decideX w) :=
  (P.self.test P.self.indexN.numeral).disj (framedP w)

theorem decideX_spec (w p) : decideX w p = true ↔ parameter w p := by
  simp only [decideX,parameter,Bool.or_eq_true,decide_eq_true_eq]
  exact or_congr ⟨fun e => ⟨_,e⟩,by rintro ⟨i,rfl⟩; rw [Labels.readIndex]⟩ Iff.rfl

theorem number (w n) : parameter w (Labels.numeral n) := .inl ⟨n,rfl⟩

theorem identity (w) : parameter w ident := number w 0

variable {w : System} {n i j k : Nat} {p q r t u v : T}

theorem inspectX (h : parameter w t) :
    (∃ n, t = Labels.numeral n) ∨ ∃ i j k p q, t = Levels.frame i j k p q ∧ Route w allow p q := by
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
    rcases inspectX h with ⟨n,bad⟩|⟨_,_,_,_,_,eq,d⟩
    · cases n <;> cases bad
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
  rcases inspectX h with ⟨n,rfl⟩|⟨_,_,_,_,_,rfl,g⟩
  · have e := (Labels.numeralNormal n).rigid d
    exact ⟨_,e ▸ .refl,number w n⟩
  obtain ⟨_,_,_,rfl,x,y⟩ := Levels.reduce d
  exact frameX.mpr ((Route.beta x).2.trans (g.trans (Route.beta y).1))

theorem betaX (d : Red p q) : AnswerX w p ↔ AnswerX w q :=
  Classification.Returns.stable (returnsX w) d


theorem pass {b : Twin w} (h : Mirror b p q) (x : parameter w p) : Reaches (parameter w) q := by
  rcases inspectX x with ⟨n,rfl⟩|⟨_,_,_,_,_,rfl,d⟩
  · exact ⟨q,.refl,.inl ⟨n,h.rigid (Labels.numeralNormal n)⟩⟩
  obtain ⟨_,_,rfl,s,v⟩ := h.parts (.app (.app (.app (.var _))))
  obtain ⟨_,_,rfl,s,u⟩ := s.parts (.app (.app (.var _)))
  obtain ⟨_,_,rfl,s,c⟩ := s.parts (.app (.var _))
  rw [c.clock,s.rigid (.app (.var _) (.var _) (.var _))]
  exact frameX.mpr (u.connected.symm.trans (d.trans v.connected))

theorem forced (h : EqX w p q) : Route w allow p q := by
  have y := (named_equiv (.active (parameter w))).mp h
  let tag := T.var 0 ⬝ T.var 0 ⬝ clock 0 ⬝ p
  have r := y (Context.right loop (.right tag .hole))
  change SA (parameter w) (loop ⬝ (tag ⬝ p.ren id)) ↔
    SA (parameter w) (loop ⬝ (tag ⬝ q.ren id)) at r
  rw [ren_id,ren_id,channel,channel] at r
  exact (frameX (i := 0) (j := 0) (k := 0)).mp (r.mp
    ((frameX (i := 0) (j := 0) (k := 0)).mpr (Route.refl p)))

end TLCA18.Hits
