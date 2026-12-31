noncomputable section
set_option linter.unusedVariables false
namespace FZ
inductive B : Type | t | f
structure U : Type
structure P (α : Type) (β : Type) : Type where
  fst : α
  snd : β
inductive W : Type | l | n (a b : W)
structure Sub (α : Type) (q : α → Prop) : Type where
  v : α
  h : q v
inductive Vec (α : Type) : Nat → Type | nil : Vec α 0 | cons (n : Nat) (a : α) (v : Vec α n) : Vec α (Nat.succ n)
inductive Ph (α : Type) (x : α) : Type | mk : Ph α x
inductive HO (F : Type → Type) : Type | mk (a : F Nat) : HO F
inductive HB (F : Type → Type) (α : Type) : Type | mk (a : F α) : HB F α
inductive Fn (α β : Type) : Type | mk (f : α → β) : Fn α β
inductive Neg (α : Type) : Type | mk (f : α → Nat) : Neg α
inductive Ix (α : Type) : α → Type | mk (a : α) : Ix α a
inductive Rose (α : Type) : Type | mk (a : α) (l : List (Rose α)) : Rose α
inductive PW (α : Type) : Prop | mk (a : α) : PW α
inductive Dep (α : Type) (β : α → Type) : Type | mk (a : α) (b : β a) : Dep α β
structure Sg (α : Type) (q : α → Prop) : Type where
  val : α
  prf : q val
inductive Two (α : Type) : Nat → Type | l (n : Nat) (a : α) : Two α n | r (n : Nat) (t : Two α (Nat.succ n)) : Two α n
def Idn (α : Type) : Type := α
def Lst (α : Type) : Type := List α
inductive C2 (F : Type → Type → Type) (α β : Type) : Type | mk (a : F α β) : C2 F α β
inductive CC (F : Type → Type) (α : Type) : Type | mk (a : F (F α)) : CC F α
inductive CD (F G : Type → Type) (α : Type) : Type | mk (a : F (G α)) (b : G α) : CD F G α
inductive CL (F : Type → Type) (α : Type) : Type | mk (a : let G := F; G α) : CL F α
inductive CM (F : Type → Type) (α : Type) : Type | mk (a : (fun G : Type → Type => G α) F) : CM F α
inductive CN (F : Type → Type) (α : Type) : Type | mk (a : (fun x : Type => F x) α) : CN F α
inductive CO (F : Type → Type) (α : Type) : Type | mk (a : let x := α; F x) : CO F α
inductive CP (F : Type → Type) (α : Type) : Type | mk (n : Nat) (f : Nat → F α) (g : F α → Nat) : CP F α
inductive CQ (F : Type → Type) (α : Type) : Type | mk (n : Nat) (f : Nat → F α) (g : (n : Nat) → F Nat) : CQ F α
inductive CR (F : Type → Nat → Type) (α : Type) : Type | mk (n : Nat) (f : F α n) (g : F α 0) : CR F α
inductive CS (F : Nat → Type) : Type | mk (n : Nat) (f : F n) (g : F 0) : CS F
inductive CT (F : Type → Type) (α : Type) : Type | mk (a : List (F α)) : CT F α
inductive CU (H : (Type → Type) → Type → Type) (F : Type → Type) (α : Type) : Type | mk (a : H F α) : CU H F α
-- the occurrence is in something a reduction throws away
inductive DA (F : Type → Type) (α : Type) : Type | mk (a : F (let x := F α; Nat)) : DA F α
inductive DB (F : Type → Type) (α : Type) : Type | mk (a : F ((fun _ : Type => Nat) (F α))) : DB F α
inductive DC (F : Type → Type) (α : Type) : Type | mk (n : B) (a : B.rec (motive := fun _ => Type) Nat U (let x := F α; n)) : DC F α
inductive DD (F : Type → Type) (α : Type) : Type | mk (a : B.rec (motive := fun _ => Type → Type) (fun x => x) (fun x => x) B.t (let x := F α; Nat)) : DD F α
inductive DE (F : Type → Type) (α : Type) : Type | mk (a : B.rec (motive := fun _ => Type → Type) (fun x => x) (fun x => x) B.t (let x := F α; F x)) : DE F α
inductive DF (F : Type → Type) (α : Type) : Type | mk (a : B.rec (motive := fun _ => Type → Type) (fun x => x → Nat) (fun x => Nat → x) B.t (let x := F α; Nat)) : DF F α
inductive DG (F : Type → Type) (α : Type) : Type | mk (a : B.rec (motive := fun _ => Type → Type) (fun x => x → Nat) (fun x => Nat → x) B.f (let x := F α; x)) : DG F α
inductive DH (F : Type → Type) (α : Type) : Type | mk (a : (let x := F α; Nat) → F α) : DH F α
inductive DI (F : Type → Type) (α : Type) : Type | mk (a : F (let x := F α; α)) (b : F α) : DI F α
inductive DJ (F : Type → Type) (α : Type) : Type | mk (n : Nat) (a : Vec (F α) (let x := F α; n)) : DJ F α
-- or under a lambda, in what a recursor waits for
def tyB (g : Type → B) : B := g Nat
def cB (_ : Type) (b : B) : B := b
inductive DK (F : Type → Type) (α : Type) : Type | mk (a : B.rec (motive := fun _ => Type) Nat U (tyB (fun _ => cB (F α) B.t))) : DK F α
axiom a0 : Nat
axiom a1 : Nat
axiom fN : Nat → Nat
axiom gN : (Nat → Nat) → Nat
axiom kN : Nat → Nat → Nat
axiom u0 : U
axiom b0 : B
axiom w0 : W
axiom q0 : P Nat B
axiom p : Prop
axiom r : Nat → Prop
axiom h1 : p
axiom h2 : p
axiom hr : ∀ n, r n
axiom hr' : ∀ n, r n
axiom V : Nat → Type
axiom mkV : ∀ n, V n
axiom Q : (α : Type) → α → Prop
axiom ofP : p → Nat
axiom ofU : U → Nat
axiom e01 : a0 = a1
def idf (α : Type) (x : α) : α := x
def cst (α β : Type) (x : α) (_ : β) : α := x
def comp (α β γ : Type) (g : β → γ) (f : α → β) (x : α) : γ := g (f x)
def app (α β : Type) (f : α → β) (x : α) : β := f x
def dbl (n : Nat) : Nat := Nat.add n n
def tw (f : Nat → Nat) (n : Nat) : Nat := f (f n)
def nt (b : B) : B := B.rec B.f B.t b
def ite' (α : Type) (b : B) (x y : α) : α := B.rec x y b
def it (α : Type) (f : α → α) (n : Nat) (x : α) : α := Nat.rec x (fun _ y => f y) n
def sw (α β : Type) (x : P α β) : P β α := ⟨x.snd, x.fst⟩
def cur (α β γ : Type) (f : P α β → γ) (x : α) (y : β) : γ := f ⟨x, y⟩
def castN (α : Nat → Type) (a b : Nat) (h : a = b) (x : α a) : α b := Eq.rec (motive := fun b _ => α b) x h
def zero' : Nat := 0
axiom eqAx : ∀ (α : Type) (x y : α), x = y
def castA (α : Type) (x y : α) (h : x = y) (β : Type) (v : β) : β := Eq.rec (motive := fun _ _ => β) v h
def castT (α : Type) (x y : α) (h : x = y) (T : Type) : Type := Eq.rec (motive := fun _ _ => Type) T h
def idT (α : Type) : Type := α
def selT (b : B) (x y : Type) : Type := B.rec x y b
axiom TK (α : Type) (x y : α) (h : x = y) : Eq.rec (motive := fun _ _ => Type 1) Type h
def TKd (α : Type) (x y : α) (h : x = y) : Eq.rec (motive := fun _ _ => Type 1) Type h := TK α x y h
axiom Q1 : Type → Prop
axiom hQ1 : ∀ T, Q1 T
end FZ
