import BerTree

/-! A numerical upper bound for Berarducci observations.  The code below
    first turns a path into a finite list of heads which must not become
    abstractions.  A candidate reduct is then checked at one finite wave
    bound, while the head guards are checked at a second bound. -/
namespace TLCA18.Ber
open Interaction T TLCA18.Index TLCA18.Levels

abbrev State := Nat × T × List T

def pathVar (s : State) (_i : Nat) : State :=
  (0, s.2.1, s.2.2)

def pathLam (s : State) (b : T) (i : Nat) : State :=
  if i = 0 then (1, b, s.2.2) else (0, b, s.2.2)

def pathApp (s : State) (u v : T) (i : Nat) : State :=
  if i = 0 then (1, u, u :: s.2.2) else
    if i = 1 then (1, v, u :: s.2.2) else (0, v, u :: s.2.2)

def pathStepTrue (s : State) (i : Nat) : State :=
  splitT s.2.1 (fun _ => pathVar s i) (fun b => pathLam s b i)
    (fun u v => pathApp s u v i)

def pathStep (s : State) (i : Nat) : State :=
  if decide (s.1 = 1) then pathStepTrue s i else s

set_option maxHeartbeats 700000 in
theorem pathStepTrueP : P (fun z : State × Nat => pathStepTrue z.1 z.2) := by
  unfold pathStepTrue
  apply P.casesT (t := fun z : State × Nat => z.1.2.1)
  · exact P.self.fst.snd.fst
  · have b : P (fun _ : (State × Nat) × Nat => 0) := P.const 0
    have t : P (fun p : (State × Nat) × Nat => p.1.1.2.1) :=
      P.self.fst.fst.snd.fst
    have l : P (fun p : (State × Nat) × Nat => p.1.1.2.2) :=
      P.self.fst.fst.snd.snd
    simpa [pathVar] using b.mk (t.mk l)
  · have q : P (fun p : (State × Nat) × T => decide (p.1.2 = 0)) :=
      P.self.fst.snd.test (P.const 0)
    have b : P (fun _ : (State × Nat) × T => 1) := P.const 1
    have f : P (fun _ : (State × Nat) × T => 0) := P.const 0
    have t : P (fun p : (State × Nat) × T => p.2) := P.self.snd
    have l : P (fun p : (State × Nat) × T => p.1.1.2.2) :=
      P.self.fst.fst.snd.snd
    have good : P (fun p : (State × Nat) × T => (1,p.2,p.1.1.2.2)) :=
      b.mk (t.mk l)
    have bad : P (fun p : (State × Nat) × T => (0,p.2,p.1.1.2.2)) :=
      f.mk (t.mk l)
    simpa [pathLam] using q.select good bad
  · have q : P (fun p : (State × Nat) × T × T => decide (p.1.2 = 0)) :=
      P.self.fst.snd.test (P.const 0)
    have b : P (fun _ : (State × Nat) × T × T => 1) := P.const 1
    have f : P (fun _ : (State × Nat) × T × T => 0) := P.const 0
    have u : P (fun p : (State × Nat) × T × T => p.2.1) := P.self.snd.fst
    have v : P (fun p : (State × Nat) × T × T => p.2.2) := P.self.snd.snd
    have l : P (fun p : (State × Nat) × T × T => p.1.1.2.2) :=
      P.self.fst.fst.snd.snd
    have g : P (fun p : (State × Nat) × T × T => p.2.1 :: p.1.1.2.2) :=
      u.cons l
    have good : P (fun p : (State × Nat) × T × T => (1,p.2.1,p.2.1 :: p.1.1.2.2)) :=
      b.mk (u.mk g)
    have right : P (fun p : (State × Nat) × T × T => (1,p.2.2,p.2.1 :: p.1.1.2.2)) :=
      b.mk (v.mk g)
    have invalid : P (fun p : (State × Nat) × T × T => (0,p.2.2,p.2.1 :: p.1.1.2.2)) :=
      f.mk (v.mk g)
    simpa [pathApp] using q.select good (P.self.fst.snd.test (P.const 1) |>.select right invalid)

theorem pathStepP : P (fun z : State × Nat => pathStep z.1 z.2) := by
  unfold pathStep
  exact P.self.fst.fst.test (P.const 1) |>.select
    pathStepTrueP (P.self.fst)

def pathState (p : T) (w : List Nat) : State :=
  (w.reverse.foldr (fun i s => pathStep s i) (1,p,[]))

def revNat (l : List Nat) : List Nat :=
  l.foldr (fun x r => r ++ [x]) []

theorem revNat_eq (l : List Nat) : revNat l = l.reverse := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.reverse_cons]
    change (revNat l ++ [x]) = l.reverse ++ [x]
    exact congrArg (fun z => z ++ [x]) ih

theorem revNatP : P (fun l : List Nat => revNat l) := by
  unfold revNat
  apply P.foldList P.self (P.const [])
  exact P.self.snd.snd.append (P.self.snd.fst.cons (P.const []))

theorem pathStateP : P (fun z : T × List Nat => pathState z.1 z.2) := by
  have r : P (fun z : T × List Nat => revNat z.2) := revNatP.comp P.self.snd
  have z : P (fun z : T × List Nat => (1,z.1,([] : List T))) := by
    exact (P.const 1).mk (P.self.fst.mk (P.const []))
  have c : P (fun z : (T × List Nat) × Nat × State =>
      pathStep z.2.2 z.2.1) := by
    exact pathStepP.comp (P.self.snd.snd.mk P.self.snd.fst)
  have h : P (fun z : T × List Nat =>
      (revNat z.2).foldr (fun i s => pathStep s i)
        (1,z.1,([] : List T))) :=
    P.foldList (a := r) (b := z) (c := c)
  simpa [pathState,revNat_eq] using h

def lamTag (t : T) : Bool :=
  splitT t (fun _ => false) (fun _ => true) (fun _ _ => false)

def guardAt (u : T) (k : Nat) : Bool :=
  (List.range (k+1)).all fun m =>
    !(wave u m).any lamTag

theorem lamTagP : P lamTag := by
  unfold lamTag
  apply P.casesT
  · exact P.self
  · exact P.const false
  · exact P.const true
  · exact P.const false

theorem guardAtP : P (fun z : T × Nat => guardAt z.1 z.2) := by
  unfold guardAt
  have r : P (fun z : T × Nat => List.range (z.2 + 1)) :=
    P.range (P.self.snd.plus (P.const 1))
  have w : P (fun z : T × Nat => (wave z.1 z.2).any lamTag) :=
    P.any waveP (lamTagP.comp P.self.snd)
  have q : P (fun z : (T × Nat) × Nat =>
      !(wave z.1.1 z.2).any lamTag) :=
    (w.comp (P.self.fst.fst.mk P.self.snd)).neg
  exact P.all r q

def endpointCheck (t : T) (a k : Nat) : Bool :=
  match t with
  | .var i => decide (a = i + 2)
  | .lam _ => decide (a = 0)
  | .app u _ => decide (a = 1) && guardAt u k

theorem endpointCheckP : P (fun z : T × (Nat × Nat) =>
    endpointCheck z.1 z.2.1 z.2.2) := by
  unfold endpointCheck
  apply P.casesT (t := fun z : T × (Nat × Nat) => z.1)
  · exact P.self.fst
  · have x : P (fun p : (T × (Nat × Nat)) × Nat => p.1.2.1) := P.self.fst.snd.fst
    have y : P (fun p : (T × (Nat × Nat)) × Nat => p.2 + 2) := P.self.snd.plus (P.const 2)
    exact x.test y
  · exact P.self.fst.snd.fst.test (P.const 0)
  · have x : P (fun p : (T × (Nat × Nat)) × T × T => decide (p.1.2.1 = 1)) :=
      P.self.fst.snd.fst.test (P.const 1)
    have g : P (fun p : (T × (Nat × Nat)) × T × T => guardAt p.2.1 p.1.2.2) :=
      guardAtP.comp (P.self.snd.fst.mk P.self.fst.snd.snd)
    exact x.conj g

def pathCheck (q : T) (w : List Nat) (a k : Nat) : Bool :=
  let s := pathState q w
  decide (s.1 = 1) && endpointCheck s.2.1 a k && s.2.2.all (fun u => guardAt u k)

theorem guardsP : P (fun z : List T × Nat =>
    z.1.all (fun u => guardAt u z.2)) := by
  have l : P (fun z : List T × Nat => z.1) := P.self.fst
  have q : P (fun p : (List T × Nat) × T => guardAt p.2 p.1.2) :=
    guardAtP.comp (P.self.snd.mk P.self.fst.snd)
  exact P.all l q

theorem pathCheckP : P (fun z : T × (List Nat × (Nat × Nat)) =>
    pathCheck z.1 z.2.1 z.2.2.1 z.2.2.2) := by
  let st := fun z : T × (List Nat × (Nat × Nat)) =>
    pathState z.1 z.2.1
  have stP : P st := pathStateP.comp (P.self.fst.mk P.self.snd.fst)
  have st1 : P (fun z : T × (List Nat × (Nat × Nat)) => (st z).1) := P.fst stP
  have st2 : P (fun z : T × (List Nat × (Nat × Nat)) => (st z).2) := P.snd stP
  have stT : P (fun z : T × (List Nat × (Nat × Nat)) => (st z).2.1) := P.fst st2
  have stG : P (fun z : T × (List Nat × (Nat × Nat)) => (st z).2.2) := P.snd st2
  have ok : P (fun z : T × (List Nat × (Nat × Nat)) => decide ((st z).1 = 1)) :=
    st1.test (P.const 1)
  have e : P (fun z : T × (List Nat × (Nat × Nat)) =>
      endpointCheck (st z).2.1 z.2.2.1 z.2.2.2) :=
    endpointCheckP.comp (stT.mk (P.self.snd.snd.fst.mk P.self.snd.snd.snd))
  have g : P (fun z : T × (List Nat × (Nat × Nat)) =>
      (st z).2.2.all (fun u => guardAt u z.2.2.2)) :=
    guardsP.comp (stG.mk P.self.snd.snd.snd)
  have h := ok.conj e |>.conj g
  simpa [pathCheck,st] using h

def waves (p : T) (n : Nat) : List T :=
  (List.range (n+1)).flatMap (wave p)

theorem wavesP : P (fun z : T × Nat => waves z.1 z.2) := by
  have r : P (fun z : T × Nat => List.range (z.2 + 1)) :=
    P.range (P.self.snd.plus (P.const 1))
  have w : P (fun z : (T × Nat) × Nat => wave z.1.1 z.2) :=
    waveP.comp (P.self.fst.fst.mk P.self.snd)
  exact P.flatMap r w

def query (p : T) (w : List Nat) (a s k : Nat) : Bool :=
  let q : T := read (R s)
  decide (q ∈ waves p (L s)) && pathCheck q w a k

theorem queryP : P (fun z : T × List Nat × Nat × Nat × Nat =>
    query z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) := by
  let sf : (T × List Nat × Nat × Nat × Nat) → Nat := fun z => z.2.2.2.1
  let pf : (T × List Nat × Nat × Nat × Nat) → T := fun z => z.1
  let wf : (T × List Nat × Nat × Nat × Nat) → List Nat := fun z => z.2.1
  let af : (T × List Nat × Nat × Nat × Nat) → Nat := fun z => z.2.2.1
  let kf : (T × List Nat × Nat × Nat × Nat) → Nat := fun z => z.2.2.2.2
  have s : P sf := P.self.snd.snd.snd.fst
  have p : P pf := P.self.fst
  have w : P wf := P.self.snd.fst
  have a : P af := P.self.snd.snd.fst
  have k : P kf := P.self.snd.snd.snd.snd
  let qf : (T × List Nat × Nat × Nat × Nat) → T := fun z => read (R (sf z))
  let nf : (T × List Nat × Nat × Nat × Nat) → Nat := fun z => L (sf z)
  have q : P qf := (P.rightN s).decode
  have n : P nf := P.leftN s
  let wlf : (T × List Nat × Nat × Nat × Nat) → List T := fun z => waves (pf z) (nf z)
  have wl : P wlf := wavesP.comp (p.mk n)
  have m : P (fun z : T × List Nat × Nat × Nat × Nat =>
      decide (qf z ∈ wlf z)) := q.mem wl
  have pc : P (fun z : T × List Nat × Nat × Nat × Nat =>
      pathCheck (qf z) (wf z) (af z) (kf z)) :=
    pathCheckP.comp (q.mk (w.mk (a.mk k)))
  simpa [query,sf,pf,wf,af,kf,qf,nf,wlf] using m.conj pc

end TLCA18.Ber
