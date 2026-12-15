import TwoReports

/-! Finitely many compatible hypothetical trials suffice. No successful
singleton trial needs to change the reserved row in the actual table. -/
namespace TLCA18.Two
open Index Oracle Divergent Witness

variable {e : Ticket} {r a j z : Nat} {w : Word} {c d f : Box}

theorem Report.move (p : Report e r w c j z) (h : Fit r c d) : Report e r w d j z :=
  ⟨p.1,Says.move p.2 (h.off.2.edit _) h.le⟩

theorem Fit.pad (h : Fit r c d) (j : Nat) : ∃ f, Fit r d f ∧ j < f.1 := by
  let m := max d.1 (j+1)
  have k : d.1 ≤ m := Nat.le_max_left _ _
  refine ⟨(m,d.2),⟨?_,h.width,k,fun _ _ _ _ => Iff.rfl⟩,Nat.le_max_right _ _⟩
  exact fun z v => ⟨Nat.lt_of_lt_of_le (h.good z v).1 k,Nat.lt_of_lt_of_le (h.good z v).2 k⟩

/-- If neither terminal choice were available, each trial would add
one more distinct zero position to this finite list. -/
theorem finishExists (g : Good c) (u : Width (points c.2)) (e r w) :
    ∃ y, Finish e r w c y := by
  apply Classical.byContradiction
  intro no
  have go (n : Nat) : ∃ d, Fit r c d ∧ ∃ l : Word, l.Nodup ∧ l.length = n ∧
      ∀ i ∈ l, ∃ j z, j < n ∧ j < d.1 ∧ L z = i ∧ Report e r w d j z := by
    induction n with
    | zero => exact ⟨c,⟨g,u,Nat.le_refl _,fun _ _ _ _ => Iff.rfl⟩,[],by simp⟩
    | succ n ih =>
      obtain ⟨d,h,l,nd,len,old⟩ := ih
      obtain ⟨f,k,b⟩ := h.pad n
      by_cases t : ∃ v, Shot e r w f n v
      · obtain ⟨⟨m,z⟩,a,p⟩ := t
        change Fit r f m at a
        change Report e r w m n z at p
        have ext := k.trans a
        have fit := h.trans ext
        have lt := Nat.lt_of_lt_of_le b a.le
        have fresh : L z ∉ l := by
          intro i
          obtain ⟨j,y,x,v,eq,q⟩ := old _ i
          exact no ⟨_,m,fit,n,lt,.inr ⟨j,z,y,Nat.lt_of_lt_of_le v ext.le,
            (Nat.ne_of_lt x).symm,eq.symm,p,q.move ext,rfl⟩⟩
        refine ⟨m,fit,L z :: l,List.nodup_cons.mpr ⟨fresh,nd⟩,by simp [len],?_⟩
        intro i v
        rcases List.mem_cons.mp v with rfl|t
        · exact ⟨n,z,Nat.lt_succ_self _,lt,rfl,p⟩
        · obtain ⟨j,y,x,v,eq,q⟩ := old i t
          exact ⟨j,y,Nat.lt_succ_of_lt x,Nat.lt_of_lt_of_le v ext.le,eq,q.move ext⟩
      · exact (no ⟨_,f,h.trans k,n,b,.inl ⟨t,rfl⟩⟩).elim
  obtain ⟨d,_,l,nd,len,all⟩ := go (w.length+1)
  have sub : l ⊆ List.range w.length := by
    intro i v
    obtain ⟨_,z,_,_,eq,q⟩ := all i v
    exact List.mem_range.mpr (eq ▸ q.1.1)
  have small := nd.length_le_of_subset sub
  rw [len,List.length_range] at small
  exact Nat.not_succ_le_self _ small

abbrev Output := Reg × Box

def Outcome (e : Ticket) (c : Box) (y : Output) :=
  ((¬ ∃ a, Start e c.1 (reserve c) a) ∧ y = (done,reserve c)) ∨
  ∃ a, Start e c.1 (reserve c) a ∧
    ((∃ v, Loop e c.1 a.1 v ∧ y = (waiting c.1 v,edit v.1 c.1 v.2.1)) ∨
      ((¬ ∃ v, Loop e c.1 a.1 v) ∧ y.1 = done ∧ Finish e c.1 a.2 a.1 y.2))

theorem outcomeExists (e c) : ∃ y, Outcome e c y := by
  by_cases h : ∃ a, Start e c.1 (reserve c) a
  · obtain ⟨a,t⟩ := h
    by_cases g : ∃ v, Loop e c.1 a.1 v
    · obtain ⟨v,q⟩ := g
      exact ⟨_,.inr ⟨a,t,.inl ⟨v,q,rfl⟩⟩⟩
    · obtain ⟨d,f⟩ := finishExists t.2.good t.2.width e c.1 a.2
      exact ⟨(done,d),.inr ⟨a,t,.inr ⟨g,rfl,f⟩⟩⟩
  · exact ⟨_,.inl ⟨h,rfl⟩⟩

theorem Finish.fit (p : Finish e r w c d) (h : r < c.1) : Fit r c d := by
  obtain ⟨f,q,j,u,t⟩ := p
  have lt := Nat.lt_of_lt_of_le h q.le
  rcases t with ⟨_,rfl⟩|⟨k,_,_,v,_,_,_,_,rfl⟩
  · exact q.edit lt (by simp [Small,u]) (fewOne _)
  · exact q.edit lt (by simp [Small,u,v]) (fewTwo _ _)

end TLCA18.Two
