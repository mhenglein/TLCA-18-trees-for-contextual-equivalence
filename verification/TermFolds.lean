import DataFolds

/-! Object-language programs operate on codes of terms, even open
terms. They do not run the syntax supplied as their data. -/
namespace TLCA18.Realizer
open Interaction T

variable {α : Type} [Model α]

def foldT (t : T) (v : Nat → α) (l : α → α) (a : α → α → α) : α :=
  match t with
  | .var i => v i
  | .lam p => l (foldT p v l a)
  | .app p q => a (foldT p v l a) (foldT q v l a)

instance syntaxTree : Model T where
  holds t p := ∀ {δ : Type} [Model δ] {v : Nat → δ} {l : δ → δ} {a : δ → δ → δ}
    {x y z : T}, x.Closed → holds v x → y.Closed → holds l y → z.Closed → holds a z →
    holds (foldT t v l a) (p ⬝ x ⬝ y ⬝ z)
  back d h := fun a b c k s t => Model.back (((d.left _).left _).left _) (h a b c k s t)

theorem Real.tree : Real (@foldT α) := by
  refine ⟨ident,(Mode.probes .weak).1,?_⟩
  intro u p _ h v x i r l y j s a z k t
  exact Model.back ((((H.root (b := .var 0) (u := p)).hs.left x).left y).left z)
    (h i r j s k t)

def vcode := lam (lam (lam (lam (.var 2 ⬝ .var 3))))
def lcode := lam (lam (lam (lam (.var 1 ⬝ (.var 3 ⬝ .var 2 ⬝ .var 1 ⬝ .var 0)))))
def acode := lam (lam (lam (lam (lam (.var 0 ⬝ (.var 4 ⬝ .var 2 ⬝ .var 1 ⬝ .var 0)
    ⬝ (.var 3 ⬝ .var 2 ⬝ .var 1 ⬝ .var 0))))))

theorem Real.varCode : Real T.var := by
  refine ⟨vcode,by simp [vcode,Closed,Scoped],?_⟩
  intro n p d h δ m v l a x y z i r j s k t
  refine Model.back ?_ (r d h)
  refine .step (.left (.left (.left .root))) (.step (.left (.left .root))
    (.step (.left .root) (.step .root ?_)))
  simp only [inst,T.sub,up,ext,T.ren,d.ren,d.sub,i.ren,i.sub]
  exact .refl

theorem Real.lamCode : Real T.lam := by
  refine ⟨lcode,by simp [lcode,Closed,Scoped],?_⟩
  intro u p d h δ m v l a x y z i r j s k t
  refine Model.back ?_ (s (((d.app i).app j).app k) (h i r j s k t))
  refine .step (.left (.left (.left .root))) (.step (.left (.left .root))
    (.step (.left .root) (.step .root ?_)))
  simp only [inst,T.sub,up,ext,T.ren,d.ren,d.sub,i.ren,i.sub,j.ren,j.sub]
  exact .refl

theorem Real.appCode : Real T.app := by
  refine ⟨acode,by simp [acode,Closed,Scoped],?_⟩
  intro u p d h w q b g δ m v l a x y z i r j s k t
  refine Model.back ?_ (t (((d.app i).app j).app k) (h i r j s k t)
    (((b.app i).app j).app k) (g i r j s k t))
  refine .step (.left (.left (.left (.left .root)))) (.step (.left (.left (.left .root)))
    (.step (.left (.left .root)) (.step (.left .root) (.step .root ?_))))
  simp only [inst,T.sub,up,ext,T.ren,d.ren,d.sub,b.ren,b.sub,i.ren,i.sub,j.ren,j.sub]
  exact .refl

theorem Real.recTree (f : T → α) (v : Nat → α) (l : α → α) (a : α → α → α)
    (i : ∀ n, f (.var n) = v n) (j : ∀ p, f (.lam p) = l (f p))
    (k : ∀ p q, f (p ⬝ q) = a (f p) (f q))
    (r : Real v) (s : Real l) (t : Real a) : Real f := by
  have e : f = fun p => foldT p v l a := by
    funext p
    induction p with
    | var n => exact i n
    | lam p ih => exact (j p).trans (congrArg l ih)
    | app p q x y => rw [k,x,y,foldT]
  rw [e]
  assemble [Real.tree]

theorem Real.enterRen : Real upRen := by
  have e : upRen = fun f n => Realizer.primitive n (fun i _ => (f i).succ) 0 := by
    funext f n
    rw [unfoldPrimitive]
    cases n <;> rfl
  rw [e]
  assemble [Real.primitive,Real.succ,Real.num 0]

theorem Real.ext : Real Interaction.ext := by
  have e : Interaction.ext = fun a f n => Realizer.primitive n (fun i _ => f i) a := by
    funext a f n
    rw [unfoldPrimitive]
    cases n <;> rfl
  rw [e]
  assemble [Real.primitive]

theorem Real.flip {β γ : Type} [Model β] [Model γ] {f : α → β → γ} (h : Real f) :
    Real (fun y x => f x y) := by assemble []

theorem Real.rename : Real T.ren := by
  have t : Real (fun (p : T) f => p.ren f) := by
    apply Real.recTree _ (fun i f => T.var (f i)) (fun p f => lam (p (upRen f)))
      (fun p q f => p f ⬝ q f) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    · assemble [Real.varCode]
    · assemble [Real.lamCode,Real.enterRen]
    · assemble [Real.appCode]
  exact t.flip

theorem Real.liftSub : Real Interaction.up := by
  have e : Interaction.up = fun s => Interaction.ext (.var 0) (fun i => (s i).ren Nat.succ) := rfl
  rw [e]
  assemble [Real.ext,Real.varCode,Real.num 0,Real.rename,Real.succ]

theorem Real.subst : Real T.sub := by
  have t : Real (fun (p : T) f => p.sub f) := by
    apply Real.recTree _ (fun i f => f i) (fun p f => lam (p (Interaction.up f)))
      (fun p q f => p f ⬝ q f) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    · assemble []
    · assemble [Real.lamCode,Real.liftSub]
    · assemble [Real.appCode]
  exact t.flip

theorem Real.instantiate : Real T.inst := by
  unfold T.inst
  assemble [Real.subst,Real.ext,Real.varCode]

theorem Real.below (f : T → α) (v : Nat → α) (l : T → α → α)
    (a : T → T → α → α → α) (i : ∀ n, f (.var n) = v n)
    (j : ∀ p, f (.lam p) = l p (f p)) (k : ∀ p q, f (p ⬝ q) = a p q (f p) (f q))
    (r : Real v) (s : Real l) (t : Real a) : Real f := by
  have h : Real (fun p => (p,f p)) := by
    apply Real.recTree _ (fun n => (T.var n,v n))
      (fun x => (.lam x.1,l x.1 x.2)) (fun x y => (x.1 ⬝ y.1,a x.1 y.1 x.2 y.2))
    · intro n; rw [i]
    · intro p; rw [j]
    · intro p q; rw [k]
    · assemble [Real.varCode]
    · assemble [Real.lamCode]
    · assemble [Real.appCode]
  exact Real.combine (f := fun _ : T => @Prod.snd T α) (g := fun p => (p,f p)) (Real.const Real.snd) h

theorem Real.head : Real Upper.root := by
  apply Real.below _ (fun _ _ => []) (fun p _ q => [p.inst q]) (fun _ _ _ _ _ => [])
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  · assemble [Real.nil]
  · assemble [Real.instantiate,Real.cons,Real.nil]
  · assemble [Real.nil]

theorem Real.next : Real Upper.next := by
  apply Real.below _ (fun _ => []) (fun _ l => l.map T.lam)
    (fun f a l r => Upper.root f a ++ l.map (· ⬝ a) ++ r.map (f ⬝ ·))
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  · assemble [Real.nil]
  · assemble [Real.map,Real.lamCode]
  · assemble [Real.head,Real.append,Real.map,Real.appCode]

theorem Real.plus : Real (HAdd.hAdd : Nat → Nat → Nat) := Real.add
theorem Real.times : Real (HMul.hMul : Nat → Nat → Nat) := Real.mul

theorem Real.pairing : Real Coding.pair := by
  unfold Coding.pair
  assemble [Real.plus,Real.times]

theorem Real.number : Real Coding.number := by
  apply Real.recTree _ (fun i => 3*i) (fun n => 3*n+1)
    (fun x y => 3*Coding.pair x y+2) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  · assemble [Real.num 3,Real.times]
  · assemble [Real.num 3,Real.num 1,Real.times,Real.plus]
  · assemble [Real.num 3,Real.num 2,Real.times,Real.plus,Real.pairing]

theorem Real.termEq : Real (@equals T _) := by
  have e : @equals T _ = fun a b => equals (Coding.number a) (Coding.number b) := by
    funext a b
    apply Bool.eq_iff_iff.mpr
    simp only [equals,decide_eq_true_eq]
    exact ⟨congrArg _,Coding.unique⟩
  rw [e]
  assemble [Real.natEq,Real.number]

theorem Real.literal (t : T) : Real t := by
  induction t with
  | var i => exact Real.varCode.ap (Real.num i)
  | lam _ h => exact Real.lamCode.ap h
  | app _ _ h k => exact (Real.appCode.ap h).ap k

end TLCA18.Realizer
