import Classification

/-! A finite certificate game for recovery. The input is a Boolean
    enumeration by stages, with no monotonicity or decidability promise. -/
namespace TLCA18.Upper
open Interaction T Universal Classification

variable {p q r A B : T}

def root : T → T → List T
  | .lam b, a => [b.inst a]
  | _, _ => []

def next : T → List T
  | .var _ => []
  | .lam b => (next b).map T.lam
  | .app f a => root f a ++ (next f).map (· ⬝ a) ++ (next a).map (f ⬝ ·)

theorem step : q ∈ next p ↔ Beta p q := by
  constructor
  · induction p generalizing q with
    | var => simp [next]
    | lam _ ih =>
      simp only [next,List.mem_map]
      rintro ⟨_,k,rfl⟩
      exact .lam (ih k)
    | app f a l r =>
      simp only [next,List.mem_append,List.mem_map]
      rintro ((k|⟨_,k,rfl⟩)|⟨_,k,rfl⟩)
      · cases f <;> simp [root] at k
        subst q
        exact .root
      · exact .left (l k)
      · exact .right (r k)
  · intro d
    induction d with
    | root => simp [next,root]
    | lam _ ih => simp [next,ih]
    | left _ ih => exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem ih))
    | right _ ih => exact List.mem_append_right _ (List.mem_map_of_mem ih)

abbrev Path := List T

def walk (p : T) (q : T) : Path → Bool
  | [] => decide (p = q)
  | t :: ts => decide (t ∈ next p) && walk t q ts

theorem sound {w} (h : walk p q w = true) : Red p q := by
  apply reduction.mpr
  induction w generalizing p with
  | nil => simp [walk] at h; subst q; exact .refl
  | cons _ _ ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq,step] at h
    exact .step h.1 (ih h.2)

theorem path (d : Red p q) : ∃ w, walk p q w = true := by
  replace d := reduction.mp d
  induction d with
  | refl => exact ⟨[],by simp [walk]⟩
  | @step a b c h _ ih =>
    obtain ⟨w,k⟩ := ih
    exact ⟨b :: w,by simp [walk,step,h,k]⟩

inductive Plan where
  | keep
  | lam (b : Plan)
  | app (f a : Plan)
  | cut (w : Path)

def edit (A B : T) (p q : T) : Plan → Bool
  | .keep => decide (p = q)
  | .lam b => match p, q with
    | .lam u, .lam v => edit A B u v b
    | _, _ => false
  | .app f a => match p, q with
    | .app u v, .app s t => edit A B u s f && edit A B v t a
    | _, _ => false
  | .cut w => decide (q = B) && walk A p w

theorem valid {e} (h : edit A B p q e = true) : Edit A B p q := by
  induction e generalizing p q with
  | keep => simp [edit] at h; subst q; exact .refl _
  | lam _ ih => cases p <;> cases q <;> simp [edit] at h; exact .lam (ih h)
  | app _ _ l r =>
    cases p <;> cases q <;> simp [edit] at h
    exact .app (l h.1) (r h.2)
  | cut w => simp [edit] at h; rw [h.1]; exact .replace (sound h.2)

theorem plan (d : Edit A B p q) : ∃ e, edit A B p q e = true := by
  induction d with
  | var => exact ⟨.keep,by simp [edit]⟩
  | lam _ ih =>
    obtain ⟨e,h⟩ := ih
    exact ⟨.lam e,h⟩
  | app _ _ l r =>
    obtain ⟨e,h⟩ := l
    obtain ⟨f,k⟩ := r
    exact ⟨.app e f, Bool.and_eq_true_iff.mpr ⟨h,k⟩⟩
  | replace d =>
    obtain ⟨w,h⟩ := path d
    exact ⟨.cut w,by simp [edit,h]⟩

abbrev Stage := T → Nat → Bool
def language (f : Stage) (p : T) := ∃ i, f p i = true

structure Visit where
  term : T
  steps : Path
  time : Nat

def reaches (f : Stage) (p : T) (v : Visit) := walk p v.term v.steps && f v.term v.time

variable {f : Stage}

theorem visit : Reaches (language f) p ↔ ∃ v, reaches f p v = true := by
  constructor
  · rintro ⟨q,d,i,h⟩
    obtain ⟨w,k⟩ := path d
    exact ⟨⟨q,w,i⟩,Bool.and_eq_true_iff.mpr ⟨k,h⟩⟩
  · rintro ⟨v,h⟩
    obtain ⟨d,k⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨_,sound d,_,k⟩

structure Change where
  before : T
  after : T
  time : Nat
  action : Plan

def escapes (f : Stage) (A B : T) (c : Change) (v : Visit) :=
  f c.before c.time && edit A B c.before c.after c.action && !reaches f c.after v

theorem escape : Escapes (language f) A B ↔ ∃ c, ∀ v, escapes f A B c v = true := by
  constructor
  · rintro ⟨p,q,⟨i,h⟩,d,k⟩
    obtain ⟨e,g⟩ := plan d
    refine ⟨⟨p,q,i,e⟩,fun v => ?_⟩
    have miss : reaches f q v ≠ true := fun u => k (visit.mpr ⟨_,u⟩)
    simp [escapes,h,g,Bool.eq_false_iff.mpr miss]
  · rintro ⟨c,h⟩
    simp only [escapes,Bool.and_eq_true,Bool.not_eq_true'] at h
    have d := (h ⟨A,[],0⟩).1
    refine ⟨_,_,⟨_,d.1⟩,valid d.2,fun r => ?_⟩
    obtain ⟨v,k⟩ := visit.mp r
    exact Bool.false_ne_true ((h v).2.symm.trans k)

inductive Challenge where
  | back (p q : T) (time : Nat) (w : Path)
  | separate (A B : T)

inductive Answer where
  | found (v : Visit)
  | joined (r : T) (left right : Path)
  | forward (c : Change)
  | reverse (c : Change)

def compare (f : Stage) (A B : T) (a : Answer) (v : Visit) :=
  match a with
  | .found _ => false
  | .joined r l t => walk A r l && walk B r t
  | .forward c => escapes f A B c v
  | .reverse c => escapes f B A c v

def check (f : Stage) (d : Challenge) (a : Answer) (v : Visit) :=
  match d with
  | .back p q i w =>
    !(f p i && walk p q w) || (match a with
      | .found z => reaches f q z
      | _ => false)
  | .separate A B => !(decide (width A = 0 ∧ width B = 0)) || compare f A B a v

theorem game (f : Stage) :
    Recovers (language f) ↔ ∀ d, ∃ a, ∀ v, check f d a v = true := by
  rw [classify]
  let dummy : Visit := ⟨.var 0,[],0⟩
  constructor
  · rintro ⟨back,sep⟩ d
    cases d with
    | back p q i w =>
      by_cases h : f p i = true ∧ walk p q w = true
      · obtain ⟨z,e⟩ := visit.mp (back ⟨i,h.1⟩ (sound h.2))
        exact ⟨.found z,fun _ => by simp [check,e]⟩
      · have k := Bool.eq_false_iff.mpr (mt Bool.and_eq_true_iff.mp h)
        exact ⟨.found dummy,fun _ => by simp [check,k]⟩
    | separate A B =>
      by_cases h : width A = 0 ∧ width B = 0
      · by_cases k : A ≋ B
        · obtain ⟨r,g,t⟩ := k
          obtain ⟨l,u⟩ := path g
          obtain ⟨s,v⟩ := path t
          exact ⟨.joined r l s,fun _ => by simp [check,compare,u,v]⟩
        · rcases sep (scope_width (Nat.le_of_eq h.1)) (scope_width (Nat.le_of_eq h.2)) k with g|g
          · obtain ⟨c,d⟩ := escape.mp g
            exact ⟨.forward c,fun v => by simp [check,compare,d v]⟩
          · obtain ⟨c,d⟩ := escape.mp g
            exact ⟨.reverse c,fun v => by simp [check,compare,d v]⟩
      · exact ⟨.found dummy,fun _ => by simp [check,h]⟩
  · intro win
    constructor
    · rintro p q ⟨i,k⟩ d
      obtain ⟨w,g⟩ := path d
      obtain ⟨a,e⟩ := win (.back p q i w)
      have u := e dummy
      cases a <;> simp [check,k,g] at u
      exact visit.mpr ⟨_,u⟩
    · intro A B ca cb ne
      have ha := Nat.eq_zero_of_le_zero (width_le ca)
      have hb := Nat.eq_zero_of_le_zero (width_le cb)
      obtain ⟨a,e⟩ := win (.separate A B)
      have good : ∀ v, compare f A B a v = true := by simpa [check,ha,hb] using e
      cases a with
      | found => cases good dummy
      | joined r l t =>
        obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (good dummy)
        exact (ne ⟨r,sound u,sound v⟩).elim
      | forward => exact .inl (escape.mpr ⟨_,good⟩)
      | reverse => exact .inr (escape.mpr ⟨_,good⟩)

theorem decidableGame (g : T → Bool) :
    Recovers (fun p => g p = true) ↔ ∀ d, ∃ a, ∀ v, check (fun p _ => g p) d a v = true := by
  have e : (fun p => g p = true) = language (fun p _ => g p) := by
    funext p
    simp [language]
  rw [e,game]

end TLCA18.Upper
