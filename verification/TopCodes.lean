import BerStream

/-! Encode all one-hole contexts, including arbitrary capture of free
indices in the input. A frame is a left or right application or a binder. -/
namespace TLCA18.Ber
open Interaction T Index

abbrev Frames := List (Nat × T)

def surround (k : Nat × T) (C : Context) :=
  if decide (k.1 = 0) then Context.left C k.2 else
  if decide (k.1 = 1) then Context.right k.2 C else Context.bind (k.1-2) C

def context (l : Frames) := l.foldr surround Context.hole

def frame (k : Nat × T) (u : T) :=
  if decide (k.1 = 0) then u ⬝ k.2 else
  if decide (k.1 = 1) then k.2 ⬝ u else lam u

def update (i : Nat) (k : Nat × T) (n : Nat) :=
  if decide (k.1 = 0) || decide (k.1 = 1) then n else
  if decide (i = k.1-2) then 0 else n+1

def capture (l : Frames) (σ : Nat → Nat) (i : Nat) :=
  l.reverse.foldr (update i) (σ i)

theorem covers (C : Context) : ∃ l, context l = C := by
  induction C with
  | hole => exact ⟨[],rfl⟩
  | bind i _ ih =>
    obtain ⟨l,rfl⟩ := ih
    exact ⟨(i+2,ident)::l,rfl⟩
  | left _ u ih =>
    obtain ⟨l,rfl⟩ := ih
    exact ⟨(0,u)::l,rfl⟩
  | right u _ ih =>
    obtain ⟨l,rfl⟩ := ih
    exact ⟨(1,u)::l,rfl⟩

theorem plugging (l : Frames) (p : T) (σ) :
    (context l).fill p σ = l.foldr frame (p.ren (capture l σ)) := by
  induction l generalizing σ with
  | nil => rfl
  | cons k l ih =>
    have d : capture (k::l) σ = capture l (fun i => update i k (σ i)) := by
      funext i
      simp [capture]
    rw [d]
    change (surround k (context l)).fill p σ = frame k _
    rcases k with ⟨_ | _ | j,u⟩
    · simpa [surround,frame,update,Context.fill] using congrArg (· ⬝ u) (ih σ)
    · simpa [surround,frame,update,Context.fill] using congrArg (u ⬝ ·) (ih σ)
    · simp [surround,frame,update,Context.fill]
      exact ih (enter j σ)

theorem reverseP : P (fun l : Frames => l.reverse) := by
  have e (l : Frames) : l.reverse = l.foldr (fun k r => r ++ [k]) [] := by
    induction l <;> simp_all
  simp only [e]
  apply P.foldList (f := fun _ k r => r ++ [k]) P.self (P.const [])
  numeric []

theorem captureP : P (fun z : Frames × Nat => capture z.1 id z.2) := by
  apply P.foldList (f := fun z => update z.2) (reverseP.comp P.self.fst) P.self.snd
  unfold update
  numeric []

/-- Free indices move through the ambient context. Bound indices stay fixed. -/
def liftAt (l : Frames) (d i : Nat) :=
  if decide (i+1-d = 0) then i else capture l id (i-d) + d

theorem liftUp (l d) : upRen (liftAt l d) = liftAt l (d+1) := by
  funext i
  cases i with
  | zero => simp [upRen,liftAt]
  | succ i => simp [upRen,liftAt]; split <;> rfl

theorem captureTerm : P (fun z : Frames × T => z.2.ren (capture z.1 id)) := by
  have h : P (fun z : Frames × T × Nat => z.2.1.ren (liftAt z.1 z.2.2)) := by
    apply P.tree (fun l t d => t.ren (liftAt l d)) (fun l d i => .var (liftAt l d i))
      (fun _ _ _ b => .lam b) (fun _ _ _ _ p q => p ⬝ q)
    · intros; rfl
    · intros; rw [ren_lam,liftUp]
    · intros; rfl
    · unfold liftAt
      apply P.var
      apply P.select _ P.self.snd.snd
      · exact (captureP.comp (P.self.fst.mk (P.self.snd.snd.minus P.self.snd.fst))).plus
          P.self.snd.fst
      · numeric []
    · numeric []
    · numeric []
  have e (l : Frames) : liftAt l 0 = capture l id := by funext i; simp [liftAt]
  simpa only [e] using h.comp (P.self.fst.mk (P.self.snd.mk (P.const 0)))

theorem fillP : P (fun z : Frames × T => (context z.1).fill z.2 id) := by
  simp only [plugging]
  apply P.foldList (f := fun _ => frame) P.self.fst captureTerm
  unfold frame
  numeric []

theorem encodedContexts {O : T → Prop} {p q} : EquivAt O p q ↔
    ∀ n : Nat, O ((context (read n)).fill p id) ↔ O ((context (read n)).fill q id) := by
  constructor
  · exact fun h _ => h _
  · intro h C
    obtain ⟨l,rfl⟩ := covers C
    simpa using h (code l)

end TLCA18.Ber
