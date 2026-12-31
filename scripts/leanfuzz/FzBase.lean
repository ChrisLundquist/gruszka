/- The declarations the generators build on; run.sh exports them all. -/
noncomputable section
set_option linter.unusedVariables false
namespace FZ
inductive B : Type | t | f
structure U : Type
structure P (α : Type) (β : Type) : Type where
  fst : α
  snd : β
inductive W : Type | l | n (a b : W)

-- Terms.lean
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

-- Containers for Ind.lean, which finds them by their types: whatever is made
-- of `Type`, `Prop`, `Nat` and arrows alone. A new one is only a line here.
inductive Vec (α : Type) : Nat → Type | nil : Vec α 0 | cons (n : Nat) (a : α) (v : Vec α n) : Vec α (Nat.succ n)
inductive Two (α : Type) : Nat → Type | l (n : Nat) (a : α) : Two α n | r (n : Nat) (t : Two α (Nat.succ n)) : Two α n
inductive Mat (α : Type) : Nat → Nat → Type | mk (n : Nat) (a : α) (v : Mat α n 0) : Mat α 0 n | z : Mat α 0 0
inductive Ph (α : Type) (x : α) : Type | mk : Ph α x
inductive Dep (α : Type) (β : α → Type) : Type | mk (a : α) (b : β a) : Dep α β
inductive Fn (α β : Type) : Type | mk (f : α → β) : Fn α β
inductive Neg (α : Type) : Type | mk (f : α → Nat) : Neg α
inductive Rose (α : Type) : Type | mk (a : α) (l : List (Rose α)) : Rose α
inductive PW (α : Type) : Prop | mk (a : α) : PW α
def Idn (α : Type) : Type := α
def Lst (α : Type) : Type := List α
def Dr (_ : Type) (α : Type) : Type := α
inductive HO (F : Type → Type) : Type | mk (a : F Nat) : HO F
inductive EV (α : Type) (F : Type → Type) : Type | mk (a : F α) : EV α F
inductive EU (F : (Type → Type) → Type) (G : Type → Type) : Type | mk (a : F G) (b : F List) : EU F G
inductive C2 (F : Type → Type → Type) (α β : Type) : Type | mk (a : F α β) : C2 F α β
inductive EG (F : Type → Type → Type) (α β : Type) : Type | mk (a : F (F α β) (let x := F α β; β)) (b : F α β) : EG F α β
inductive CD (F G : Type → Type) (α : Type) : Type | mk (a : F (G α)) (b : G α) : CD F G α
inductive EB (F G : Type → Type) (α : Type) : Type | mk (a : F α) (b : G (F α)) (c : Nat → G α) : EB F G α
inductive CU (H : (Type → Type) → Type → Type) (F : Type → Type) (α : Type) : Type | mk (a : H F α) : CU H F α
inductive CS (F : Nat → Type) : Type | mk (n : Nat) (f : F n) (g : F 0) : CS F
inductive ET (H : (Nat → Type) → Type) (F : Nat → Type) : Type | mk (a : H F) (b : H (fun _ => Nat)) : ET H F
inductive CR (F : Type → Nat → Type) (α : Type) : Type | mk (n : Nat) (f : F α n) (g : F α 0) : CR F α
inductive EH (F : Type → Nat → Type) (α : Type) : Type | mk (n : Nat) (a : F α (let x := F α 0; n)) (b : F α (Nat.succ n)) : EH F α
inductive EI (F : Type → Nat → Type) (α : Type) : Nat → Type | mk (n : Nat) (a : F α n) : EI F α n
inductive EL.{u,v} (F : Type u → Type v) (α : Type u) : Type (max u v) | mk (a : F α) : EL F α
-- their universes are named outside the occurrences, and the blocks have none
inductive Lv.{u} (α : Type u) : Type u | mk (a : α) (x : PUnit.{u+1}) : Lv α
inductive LvF.{u,v} (F : Type u → Type v) (α : Type u) : Type (max u v) | mk (n : ULift.{max u v} Nat) (a : PUnit.{v+1} → F α) : LvF F α
mutual
inductive EJ (F : Type → Type) (α : Type) : Type | mk (a : F α) (b : EK F α) : EJ F α | z : EJ F α
inductive EK (F : Type → Type) (α : Type) : Type | mk (a : List (EJ F α)) (b : F Nat) : EK F α
end

-- a constructor returns the parameter as an index (Fam, FamL, Is) or does not
inductive Fam (α : Type) : Type → Type | mk : Fam α α
inductive FamL (α : Type) : Type → Nat → Type | mk (a : α) (n : Nat) : FamL α (List α) n | z (f : Nat → FamL α Nat 0) : FamL α Nat 1
inductive Tag (α : Type) : Type → Type | mk (a : α) : Tag α Nat | z (β : Nat) : Tag α (List Nat)
inductive Is (p : Prop) : Prop → Prop | refl : Is p p | absurd (q : Prop) (h : False) : Is p q
inductive TagP (p : Prop) : Prop → Prop | mk (h : p) : TagP p True | z (q : Prop) : TagP p q
-- in Prop
inductive PL (p : Prop) : Prop | mk (h : p) | z
inductive PF (F : Prop → Prop) (p : Prop) : Prop | mk (h : F p)
inductive PI (F : Nat → Prop) : Nat → Prop | mk (n : Nat) (a : F n) (b : F 0) : PI F n | z : PI F 0
inductive PH (F : (Nat → Prop) → Prop) (p : Nat → Prop) : Prop | mk (h : F p)
def DPL (p : Prop) : Prop := PL p

open Lean in
/-- `box X (fields)`: a container `X (F : Type → Type) (α : Type)` -/
macro "box " n:ident bs:bracketedBinder* : command => do
  let (F, α) := (mkIdent `F, mkIdent `α)
  `(inductive $n ($F : Type → Type) ($α : Type) : Type | $(mkIdent `mk):ident $bs* : $n $F $α)
box HB (a : F α)
box CC (a : F (F α))
box CL (a : let G := F; G α)
box CM (a : Nat → (fun G : Type → Type => G α) F)
box CN (a : Nat → (fun x : Type => F x) α)
box CO (a : let x := α; F x)
box CP (n : Nat) (f : Nat → F α) (g : F α → Nat)
box CQ (n : Nat) (f : Nat → F α) (g : (n : Nat) → F Nat)
box CT (a : List (F α))
box EA (n : Nat) (a : F α) (b : List (F (F α)))
box EP (a : Nat → (fun G : Type → Type => G (F α)) F)
box EQ (a : Nat → (fun x : Type => x) (F α))
-- the occurrence is in something a reduction throws away; `sel x y b` is a
-- recursor in place: `x` at `B.t`, `y` at `B.f`
local macro "sel " x:term:max y:term:max b:term:max : term => `(B.rec (motive := fun _ => Type) $x $y $b)
local macro "selF " x:term:max y:term:max b:term:max : term => `(B.rec (motive := fun _ => Type → Type) $x $y $b)
box DA (a : F (let x := F α; Nat))
box DB (a : F ((fun _ : Type => Nat) (F α)))
box DC (n : B) (a : sel Nat U (let x := F α; n))
box DD (a : (selF (fun x => x) (fun x => x) B.t) (let x := F α; Nat))
box DE (a : (selF (fun x => x) (fun x => x) B.t) (let x := F α; F x))
box DF (a : (selF (fun x => x → Nat) (fun x => Nat → x) B.t) (let x := F α; Nat))
box DG (a : (selF (fun x => x → Nat) (fun x => Nat → x) B.f) (let x := F α; x))
box DH (a : (let x := F α; Nat) → F α)
box DI (a : F (let x := F α; α)) (b : F α)
box DJ (n : Nat) (a : Vec (F α) (let x := F α; n))
box DM (a : F (let x := F α; F α))
box DN (n : B) (a : sel (F α) (let x := F α; List α) (let x := F α; B.t))
box DO (a : Nat.rec (motive := fun _ => Type) (F α) (fun _ t => F t) 2)
box DP (n : Nat) (a : Nat.rec (motive := fun _ => Type) (F α) (fun _ t => F α) n)
box DQ (a : let x := F α; x) (b : let x := F α; Nat → x) (c : let x := F α; x → Nat → B)
box DR (a : (let x := F α; Nat) → (let x := F α; F α)) (b : (fun _ : Type => Nat) (F α) → α)
box DS (a : Dr (F α) Nat) (b : Dr Nat (F α)) (c : F (Dr α Nat))
-- or under a lambda, in what a recursor waits for
def tyB (g : Type → B) : B := g Nat
def cB (_ : Type) (b : B) : B := b
axiom gB : Nat → B
box DK (a : sel Nat U (tyB fun _ => cB (F α) B.t))
box DL (a : sel (Nat → F α) U (tyB fun _ => cB α B.t))
box LA (a : Nat → sel (Nat → α) (α → Nat) (tyB fun x => cB (F α) (cB x B.f)))
box LB (a : (sel (F α) (F α → Nat) (P.mk (tyB fun _ => cB (F α) B.t) (fun _ : F α => Nat.zero)).fst))
box LC (a : sel (Nat → F α) α (B.rec (motive := fun _ => B) B.f B.t (tyB fun _ => cB (F α) B.f)))
box LD (a : (n : Nat) → sel (F α) U (tyB fun x => cB (F α) (cB x (gB n))))
-- a cast by rule K, between two forms of an occurrence
def castTy (α β : Type) (h : α = β) (T : Type) : Type := Eq.rec (motive := fun _ _ => Type) T h
axiom anyEq : ∀ α β : Type, α = β
box KA (a : castTy (F α) ((fun x => F x) α) (anyEq _ _) Nat)
box KB (a : castTy (F α) (F α) (anyEq _ _) (Nat → F α))
box KC (a : castTy (List α) (Lst α) (anyEq _ _) Nat)
box KD (a : (e : ∀ α β : Type, α = β) → castTy (F α) ((fun x => F x) α) (e _ _) Nat)
box KE (a : (e : ∀ α β : Type, α = β) → sel (castTy (F α) (F α) (e _ _) α) (castTy (F α) (F α) (e _ _) Nat) (tyB fun _ => cB (F α) B.t))

-- Containers with LEANFUZZ_ILL=1 alone (run.sh). Lean puts an auxiliary type
-- in the place of `List α`, but `@List.nil α` is still of the type `List α`:
-- the constructor is ill typed from then on, and Lean rejects the block. IllK
-- stays well typed, but Lean does not enter the index of `Tag α (F α)`, so
-- the two sides are no longer equal.
axiom el : ∀ α : Type, α
def on (α : Type) (_ : α) : Type := Nat
def pairTy (α β : Type) (q : P α β) : Type := P.rec (motive := fun _ => Type) (fun _ _ => Nat) q
box IllNil (a : on (List α) (@List.nil α))
box IllNilF (a : on (List (F α)) (@List.nil (F α)))
box IllNilL (a : on (Lst α) (@List.nil α))
box IllLen (a : on Nat (@List.length α (el (List α))))
box IllEta (a : pairTy α Nat (el (P α Nat)))
box IllLam (a : Nat → (fun _ : List α => Nat) (@List.nil α))
box IllLet (a : let _x : List α := @List.nil α; Nat)
box IllEq (a : castT (List α) (@List.nil α) (@List.nil α) (eqAx (List α) (@List.nil α) (@List.nil α)) Nat)
box IllK (a : castTy (Tag α (F α)) (let x := F α; Tag α x) (anyEq _ _) Nat)
end FZ
