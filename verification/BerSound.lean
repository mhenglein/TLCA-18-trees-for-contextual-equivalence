import BerUpper
import BerHard

/-! The guards in the finite path calculation test every visited
application, including an application at the endpoint. -/
namespace TLCA18.Ber
open Interaction T Index

theorem guard_iff (u : T) : (∀ k, guardAt u k = true) ↔ ¬ CanLam u := by
  simp only [guardAt,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,
    Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro h ⟨b,d⟩
    obtain ⟨n,w⟩ := wave_complete d
    exact h n n (Nat.le_refl _) (List.any_eq_true.mpr ⟨_,w,rfl⟩)
  · intro h k m _ y
    obtain ⟨t,r,g⟩ := List.any_eq_true.mp y
    cases t with
    | var | app => contradiction
    | lam => exact h ⟨_,wave_sound r⟩

def Present (p : T) (w : List Nat) (a : Nat) : Prop :=
  match w, p with
  | [], .var i => a = i+2
  | [], .lam _ => a = 0
  | [], .app u _ => a = 1 ∧ ¬ CanLam u
  | 0::v, .lam u => Present u v a
  | 0::v, .app u _ => ¬ CanLam u ∧ Present u v a
  | 1::v, .app u t => ¬ CanLam u ∧ Present t v a
  | _, _ => False

def walk (s : State) (w : List Nat) :=
  w.reverse.foldr (fun i r => pathStep r i) s

theorem walk_cons (s w i) : walk s (i::w) = walk (pathStep s i) w := by simp [walk]

theorem dead (p l w) : walk (0,p,l) w = (0,p,l) := by
  induction w with
  | nil => rfl
  | cons i w ih => rw [walk_cons]; exact ih

def valid (s : State) (a : Nat) :=
  s.1 = 1 ∧ (∀ k, endpointCheck s.2.1 a k = true) ∧ ∀ u ∈ s.2.2, ¬ CanLam u

theorem walk_iff (p w a l) : valid (walk (1,p,l) w) a ↔
    Present p w a ∧ ∀ u ∈ l, ¬ CanLam u := by
  induction w generalizing p l with
  | nil =>
    cases p <;> simp [valid,walk,Present,endpointCheck,guard_iff,forall_and]
  | cons i w ih =>
    rw [walk_cons]
    have miss (p l) : ¬ valid (walk (0,p,l) w) a := by simp [dead,valid]
    cases p <;> rcases i with _|_|i <;>
      simp [pathStep,pathStepTrue,pathVar,pathLam,pathApp,splitT,miss,ih,Present,
        and_assoc,and_left_comm,and_comm]

theorem path_iff (q w a) : (∀ k, pathCheck q w a k = true) ↔ Present q w a := by
  have h : valid (walk (1,q,[]) w) a ↔ Present q w a := by
    simpa using walk_iff q w a []
  rw [← h]
  simp only [pathCheck,pathState,valid,walk,Bool.and_eq_true,
    List.all_eq_true,forall_and]
  constructor
  · rintro ⟨⟨v,b⟩,z⟩
    exact ⟨of_decide_eq_true (v 0),b,fun u h => (guard_iff u).mp (fun k => z k u h)⟩
  · rintro ⟨v,b,z⟩
    exact ⟨⟨fun _ => decide_eq_true v,b⟩,fun k u h => (guard_iff u).mpr (z u h) k⟩

variable {p q : T} {w : List Nat} {a : Nat}

theorem Present.seen (d : Present q w a) : Seen q w a := by
  induction w generalizing q with
  | nil =>
    cases q with
    | var => simp [Present] at d; subst a; exact .var .refl
    | lam => simp [Present] at d; subst a; exact .lam .refl
    | app => simp [Present] at d; exact d.1.symm ▸ Seen.app .refl d.2
  | cons i w ih =>
    cases q with
    | var => rcases i with _|_|i <;> simp [Present] at d
    | lam =>
      cases i with
      | zero => exact .body .refl (ih d)
      | succ i => cases i <;> simp [Present] at d
    | app =>
      rcases i with _|_|i
      · exact .left .refl d.1 (ih d.2)
      · exact .right .refl d.1 (ih d.2)
      · simp [Present] at d

theorem simultaneousReduct (d : Seen p w a) : ∃ q, Red p q ∧ Present q w a := by
  induction d with
  | var r | lam r => exact ⟨_,r,rfl⟩
  | app r h => exact ⟨_,r,rfl,h⟩
  | body r _ ih =>
    obtain ⟨_,e,t⟩ := ih
    exact ⟨_,r.trans e.lam,t⟩
  | left r h _ ih =>
    obtain ⟨_,e,t⟩ := ih
    exact ⟨_,r.trans (e.app .refl),fun z => h (CanLam.back e z),t⟩
  | right r h _ ih =>
    obtain ⟨_,e,t⟩ := ih
    exact ⟨_,r.trans (Red.app .refl e),h,t⟩

theorem query_iff (p w a) : Seen p w a ↔ ∃ s, ∀ k, query p w a s k = true := by
  simp only [query,Bool.and_eq_true,decide_eq_true_eq,forall_and,path_iff]
  constructor
  · intro d
    obtain ⟨q,r,h⟩ := simultaneousReduct d
    obtain ⟨n,z⟩ := wave_complete r
    refine ⟨pair n (code q),?_⟩
    simp only [left,right,Index.recover]
    exact ⟨fun _ => List.mem_flatMap.mpr ⟨n,List.mem_range.mpr (Nat.lt_succ_self _),z⟩,h⟩
  · rintro ⟨s,c,h⟩
    obtain ⟨_,_,d⟩ := List.mem_flatMap.mp (c 0)
    exact h.seen.back (wave_sound d)

def observeAt (t : Nat → T) (e i j k : Nat) :=
  query (t e) (read (L i)) (R i) j k

theorem observeAtP {t : Nat → T} (h : P t) : MatrixPR (observeAt t) :=
  queryP.comp ((h.comp P.self.fst).mk (P.self.snd.fst.leftN.decode.mk
    (P.self.snd.fst.rightN.mk P.self.snd.snd)))

theorem upper {t u : Nat → T} (h : P t) (g : P u) :
    Pi₃ (fun e => Same (t e) (u e)) := by
  have e (n) : Same (t n) (u n) ↔
      ∀ i : Nat, Seen (t n) (read (L i)) (R i) ↔ Seen (u n) (read (L i)) (R i) := by
    constructor
    · exact fun z _ => z _ _
    · intro z v b; simpa using z (pair (code v) b)
  simp only [e,query_iff]
  exact equalTests (observeAtP h) (observeAtP g)

theorem berarducciComplete :
    Kleene.Complete₃ (AtFixed Same) ∧ Kleene.Complete₃ (AtPair Same) := by
  apply compareBoth _ upper
  intro S h
  obtain ⟨_,d,k⟩ := simultaneous h
  exact ⟨_,d,fun n => (k n).2.1⟩

end TLCA18.Ber
