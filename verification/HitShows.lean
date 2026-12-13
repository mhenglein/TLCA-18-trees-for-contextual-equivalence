import HitStable

/-! A finite positive certificate may change the operator by a path,
but must display both numerals at the right depth. -/
namespace TLCA18.Hits
open Interaction T Index Ber Degree Series Ribbon
open Tagged (Marker Clean)
variable {s : Store} {b : Twin (system s)} {i j k e g n : Nat} {p q r t u v : T}

def Shows (s : Store) (i : Nat) (p : T) :=
  ∃ t l, Connected s (s.body i) t ∧ (∀ a ∈ l, Allowed s a) ∧
    Red p (markSpine (decorate (R i) t) l)

theorem ofExposed (h : Exposed s i p) : Shows s i p := by
  obtain ⟨_,l,d,x,r⟩ := h
  obtain ⟨_,rfl,a⟩ := decorateRed (s.dark i) d
  exact ⟨_,l,(Route.beta a).1,x,r⟩

theorem hasMarker (u : Connected s (s.body i) t) (l : List T) :
    Marker (1 + l.length) (markSpine (decorate (R i) t) l) :=
  markList _ (mark _ (along u).2.1)

theorem extra (d : ¬ CanLam p) (x : Allowed s q) : Answer s (p ⬝ q) ↔ Answer s p :=
  (Divergent.permanent d).trans ⟨And.left,fun a => ⟨a,_,.refl,x⟩⟩

theorem readTag (h : tag i = tag j) : i = j := by
  have d := congrArg Labels.index h
  simpa [tag,Labels.readIndex] using d

theorem readBoth (h : decorate i p = decorate j q) : i = j := by
  obtain ⟨l,r⟩ := T.app.inj h
  have x := readTag (T.app.inj l).2
  have y := readTag r
  calc
    i = pair (L i) (R i) := (join i).symm
    _ = pair (L j) (R j) := by rw [x,y]
    _ = j := join j

namespace Shows

theorem base (a : Connected s (s.body i) t) : Shows s i (decorate (R i) t) :=
  ⟨_,[],a,by simp,.refl⟩

theorem back (d : Red p q) (h : Shows s i q) : Shows s i p := by
  obtain ⟨_,_,a,c,f⟩ := h
  exact ⟨_,_,a,c,d.trans f⟩

theorem push (h : Shows s i p) (x : Reaches (Allowed s) q) : Shows s i (p ⬝ q) := by
  obtain ⟨_,l,a,d,r⟩ := h
  obtain ⟨v,f,z⟩ := x
  exact ⟨_,v::l,a,by simpa using And.intro z d,by simpa [markSpine] using r.app f⟩

theorem answer (h : Shows s i p) : Answer s p ↔ Answer s (s.body i) := by
  obtain ⟨t,l,u,x,d⟩ := h
  apply (betaX d).trans
  clear d
  induction l with
  | nil =>
    have a := (along u).2.1
    exact (extra (app_not_lam a) (number _ _)).trans
      ((extra a (number _ _)).trans (along u).2.2.symm)
  | cons a l ih =>
    exact (extra (hasMarker u l).noLam (x _ (List.Mem.head _))).trans
      (ih (fun v w => x v (List.mem_cons_of_mem _ w)))

theorem forward (d : Red p q) (h : Shows s i p) : Shows s i q := by
  obtain ⟨t,l,u,x,c⟩ := h
  obtain ⟨r,f,z⟩ := d.join c
  apply back f
  clear f c
  induction l generalizing r with
  | nil =>
    obtain ⟨_,rfl,a⟩ := decorateRed (along u).2.1 z
    exact base (u.trans (Route.beta a).1)
  | cons v l ih =>
    obtain ⟨_,_,rfl,a,y⟩ := z.app_inv (hasMarker u l).noLam
    exact (ih (fun _ w => x _ (List.mem_cons_of_mem _ w)) _ a).push
      (returnsX _ (x _ (List.Mem.head _)) y)

theorem first (g : Aligned s e b) (u : Connected s (s.body i) t)
    (d : Mirror b (decorate (R i) t) q) : ∃ n, R n = R i ∧ Shows s n q := by
  have a := (along u).2.1
  cases d with
  | cell n y z =>
    obtain ⟨j,k,r,_,v,w⟩ := g n
    rw [v] at y
    obtain ⟨_,eq,_⟩ := decorateRed (s.dark j) y
    exact ⟨k,r.symm.trans (readBoth eq).symm,ofExposed (.base (w ▸ z))⟩
  | tape _ x => exact ((mark _ a).noLam (Mirror.tapeLambda x)).elim
  | app f r =>
    rw [r.rigid (Labels.numeralNormal _)]
    cases f with
    | app h k =>
      rw [k.rigid (Labels.numeralNormal _)]
      exact ⟨i,rfl,base (u.trans h.connected)⟩
    | cell n y _ =>
      obtain ⟨_,_,_,_,v,_⟩ := g n
      rw [v] at y
      cases labeled y with
      | push m => exact ((along u).1 .refl m).elim
    | tape _ x => exact ((app_not_lam a) (Mirror.tapeLambda x)).elim

theorem move (g : Aligned s e b) (d : Mirror b p q) (h : Shows s i p) :
    ∃ n, R n = R i ∧ Shows s n q := by
  obtain ⟨t,l,u,x,c⟩ := h
  obtain ⟨r,f,z⟩ := d.red c
  suffices a : ∃ n, R n = R i ∧ Shows s n r by
    obtain ⟨_,w,y⟩ := a
    exact ⟨_,w,back f y⟩
  clear f c
  induction l generalizing r with
  | nil => exact first g u z
  | cons v l ih =>
    change Mirror b (markSpine (decorate (R i) t) l ⬝ v) r at z
    cases z with
    | app y j =>
      obtain ⟨_,w,a⟩ := ih (fun _ r => x _ (List.mem_cons_of_mem _ r)) _ y
      exact ⟨_,w,a.push (pass j (x _ (List.Mem.head _)))⟩
    | tape _ a => exact ((app_not_lam (hasMarker u l).noLam) (Mirror.tapeLambda a)).elim
    | cell n y _ =>
      obtain ⟨_,_,_,_,w,_⟩ := g n
      rw [w] at y
      have v := hasMarker u l
      rw [Nat.add_comm] at v
      exact (noDeeper y (.push v)).elim

end Shows
end TLCA18.Hits
