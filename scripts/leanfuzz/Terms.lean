import Lean
import FzBase
open Lean Meta

abbrev G := StateRefT StdGen MetaM
def rnd (n : Nat) : G Nat := do let (k, g) := stdNext (← get); set g; return (k / 7) % (max n 1)
def pick [Inhabited α] (xs : Array α) : G α := do return xs[← rnd xs.size]!
def chance (n d : Nat) : G Bool := do return (← rnd d) < n

def c (n : Name) : Expr := .const n []
def N := c `Nat
def B := c `FZ.B
def U := c `FZ.U
def W := c `FZ.W
def l1 : Level := .succ .zero
def P (a b : Expr) := mkApp2 (c `FZ.P) a b
def arr (a b : Expr) := Expr.forallE `x a b .default
def lit (n : Nat) : Expr := .lit (.natVal n)
def tyPool : Array Expr := #[N, N, N, B, U, W, arr N N, arr N N, P N N, P N B, arr B N, arr (arr N N) N, arr N (arr N N), c `FZ.p, P (arr N N) U, arr U N, arr (P N N) N]
def rndTy : G Expr := pick tyPool

mutual
partial def gen (sz : Nat) (T : Expr) : G Expr := do
  let T ← instantiateMVars T
  -- a variable of the type
  let mut vars := #[]
  for d in ← getLCtx do
    if d.type == T then vars := vars.push d.toExpr
  if vars.size > 0 && (sz == 0 || (← chance 2 5)) then return ← pick vars
  if sz == 0 then return ← leaf T
  let k ← rnd 26
  if k ≥ 3 && !(← isTy T) then return ← node sz T
  match k with
  | 0 | 1 => -- beta redex
    let A ← rndTy
    let a ← gen (sz-1) A
    withLocalDeclD `y A fun y => do return mkApp (← mkLambdaFVars #[y] (← gen (sz-1) T)) a
  | 2 => let A ← rndTy
         let a ← gen (sz-1) A
         withLetDecl `z A a fun z => do
           let b ← gen (sz-1) T
           return Expr.letE `z A a (b.abstract #[z]) false
  | 3 => return mkApp2 (c `FZ.idf) T (← gen (sz-1) T)
  | 4 =>
    let A ← rndTy
    if !(← isTy A) then return ← node sz T
    return mkAppN (c `FZ.cst) #[T, A, ← gen (sz-1) T, ← gen (sz-1) A]
  | 5 =>
    let A ← rndTy
    if !(← isTy A) then return ← node sz T
    return mkAppN (c `FZ.app) #[A, T, ← gen (sz-1) (arr A T), ← gen (sz-1) A]
  | 6 => return mkAppN (.const `FZ.B.rec [l1]) #[.lam `_b B T .default, ← gen (sz-1) T, ← gen (sz-1) T, ← gen (sz-1) B]
  | 7 => return mkAppN (c `FZ.ite') #[T, ← gen (sz-1) B, ← gen (sz-1) T, ← gen (sz-1) T]
  | 8 =>
    let o ← rndTy
    if !(← isTy o) then return ← node sz T
    let q ← gen (sz-1) (P T o)
    if ← chance 1 2 then return .proj `FZ.P 0 q
    return mkApp3 (c `FZ.P.fst) T o q
  | 9 =>
    let o ← rndTy
    if !(← isTy o) then return ← node sz T
    let q ← gen (sz-1) (P o T)
    if ← chance 1 2 then return .proj `FZ.P 1 q
    return mkApp3 (c `FZ.P.snd) o T q
  | 10 =>
    let st ← withLocalDeclD `n N fun n => withLocalDeclD `ih T fun ih => do mkLambdaFVars #[n, ih] (← gen (sz-1) T)
    return mkAppN (.const `Nat.rec [l1]) #[.lam `_n N T .default, ← gen (sz-1) T, st, ← gen (sz-1) N]
  | 11 => return mkAppN (.const `FZ.U.rec [l1]) #[.lam `_u U T .default, ← gen (sz-1) T, ← gen (sz-1) U]
  | 12 =>
    let m := Expr.lam `_n N T .default
    if ← chance 1 3 then
      return mkAppN (c `FZ.castN) #[m, c `FZ.a0, c `FZ.a1, c `FZ.e01, ← gen (sz-1) T]
    let a ← gen (sz-1) N
    return mkAppN (c `FZ.castN) #[m, a, a, mkApp2 (.const `Eq.refl [l1]) N a, ← gen (sz-1) T]
  | 14 => kcast T (← gen (sz-1) T)
  | 13 => return mkAppN (c `FZ.it) #[T, ← gen (sz-1) (arr T T), lit (← rnd 4), ← gen (sz-1) T]
  | _ => node sz T

/-- `e : T` cast over `x = y`, `y` a conversion of `x` (now and then not). -/
partial def kcast (T e : Expr) : G Expr := do
  let (A, x, y) ← eqSides
  let h := mkApp3 (c `FZ.eqAx) A x y
  if ← chance 1 2 then return mkAppN (c `FZ.castA) #[A, x, y, h, T, e]
  return mkAppN (.const `Eq.rec [l1, l1]) #[A, x, .lam `y A (.lam `h (mkApp3 (.const `Eq [l1]) A x (.bvar 0)) T .default) .default, e, y, h]
partial def eqSides : G (Expr × Expr × Expr) := do
  let A ← pick #[arr N N, arr N N, arr B N, arr N (arr N N), arr (arr N N) N, N, P (arr N N) U, arr W W, arr N (arr N (arr N N))]
  let x ← gen 2 A
  let mut y := x
  for _ in [0 : 1 + (← rnd 3)] do y ← rewr0 y A
  return (A, x, y)
/-- cheap conversions at the root and one level down -/
partial def rewr0 (e A : Expr) : G Expr := do
  match ← rnd 6 with
  | 0 => return .app (.lam `y A (.bvar 0) .default) e
  | 1 => if let .forallE n D _ _ := A then return .lam n D (.app (e.liftLooseBVars 0 1) (.bvar 0)) .default else return e
  | 2 => return mkApp2 (c `FZ.idf) A e
  | 3 => whnfCore e
  | 4 => if let .lam n D b bi := e then
           return ← withLocalDecl n bi D fun v => do
             let b := b.instantiate1 v
             mkLambdaFVars #[v] (← rewr0 b (← inferType b))
         else return e
  | _ => return e
partial def isTy (T : Expr) : G Bool := do return (← inferType T) == .sort l1

partial def node (sz : Nat) (T : Expr) : G Expr := do
  if let .forallE n A b _ := T then
    if ← chance 5 6 then
      return ← withLocalDeclD n A fun x => do mkLambdaFVars #[x] (← gen (sz-1) (b.instantiate1 x))
  if T == N then
    match ← rnd 19 with
    | 0 => return mkApp (c `FZ.fN) (← gen (sz-1) N)
    | 1 => return mkApp (c `FZ.gN) (← gen (sz-1) (arr N N))
    | 2 => return mkApp2 (c `FZ.kN) (← gen (sz-1) N) (← gen (sz-1) N)
    | 3 => return mkApp (c `Nat.succ) (← gen (sz-1) N)
    | 4 | 5 => return mkApp2 (c `Nat.add) (← gen (sz-1) N) (← gen (sz-1) N)
    | 6 => return mkApp2 (c `Nat.mul) (← gen (sz-1) N) (← gen (sz-1) N)
    | 7 => return mkApp2 (c `Nat.sub) (← gen (sz-1) N) (← gen (sz-1) N)
    | 8 => return mkApp (c `FZ.dbl) (← gen (sz-1) N)
    | 9 => return mkApp2 (c `FZ.tw) (← gen (sz-1) (arr N N)) (← gen (sz-1) N)
    | 10 => return mkApp (c `FZ.ofP) (← gen (sz-1) (c `FZ.p))
    | 11 => return mkApp (c `FZ.ofU) (← gen (sz-1) U)
    | 12 | 13 => -- a function variable or term applied
      let A ← rndTy
      return mkApp (← gen (sz-1) (arr A N)) (← gen (sz-1) A)
    | 14 => return mkAppN (c `FZ.comp) #[N, N, N, ← gen (sz-1) (arr N N), ← gen (sz-1) (arr N N), ← gen (sz-1) N]
    | 15 => return mkAppN (c `FZ.cur) #[N, N, N, ← gen (sz-1) (arr (P N N) N), ← gen (sz-1) N, ← gen (sz-1) N]
    | 16 => return mkAppN (.const `FZ.W.rec [l1]) #[.lam `_w W N .default, ← gen (sz-1) N, ← withLocalDeclD `a W fun a => withLocalDeclD `b W fun b => withLocalDeclD `x N fun x => withLocalDeclD `y N fun y => do mkLambdaFVars #[a,b,x,y] (← gen (sz-1) N), ← gen (sz-1) W]
    | _ => leaf T
  else if T == B then
    match ← rnd 4 with
    | 0 => return mkApp (c `FZ.nt) (← gen (sz-1) B)
    | _ => leaf T
  else if T == W then
    if ← chance 1 2 then return mkApp2 (c `FZ.W.n) (← gen (sz-1) W) (← gen (sz-1) W) else leaf T
  else if T.isAppOfArity `FZ.P 2 then
    let a := T.appFn!.appArg!; let b := T.appArg!
    match ← rnd 5 with
    | 0 => if a == b then return mkApp3 (c `FZ.sw) b a (← gen (sz-1) (P b a)) else leaf T
    | _ => return mkApp4 (c `FZ.P.mk) a b (← gen (sz-1) a) (← gen (sz-1) b)
  else leaf T

partial def leaf (T : Expr) : G Expr := do
  if let .forallE n A b _ := T then
    if T == arr N N && (← chance 1 3) then return ← pick #[c `FZ.fN, c `Nat.succ, mkApp (c `Nat.add) (lit 1), mkApp (c `FZ.kN) (c `FZ.a0)]
    return ← withLocalDeclD n A fun x => do mkLambdaFVars #[x] (← gen 0 (b.instantiate1 x))
  if T == N then return ← pick #[c `FZ.a0, c `FZ.a1, lit 0, lit 1, lit 2, lit 5, c `Nat.zero, c `FZ.zero', lit 12]
  if T == B then return ← pick #[c `FZ.B.t, c `FZ.B.f, c `FZ.b0]
  if T == U then return ← pick #[c `FZ.U.mk, c `FZ.u0]
  if T == W then return ← pick #[c `FZ.W.l, c `FZ.w0]
  if T == c `FZ.p then return ← pick #[c `FZ.h1, c `FZ.h2]
  if T == P N B && (← chance 1 2) then return c `FZ.q0
  if T.isAppOfArity `FZ.P 2 then
    let a := T.appFn!.appArg!; let b := T.appArg!
    return mkApp4 (c `FZ.P.mk) a b (← gen 0 a) (← gen 0 b)
  throwError "leaf {T}"
end

/-- One random conversion (or, with `brk`, a random replacement) somewhere in `e`. -/
partial def rewr (brk : Bool) (e : Expr) (left : IO.Ref Nat) : G Expr := do
  if (← left.get) == 0 then return e
  -- here or below
  if ← chance 1 5 then
    let T ← inferType e
    if (← whnfR (← inferType T)) == .sort .zero || (← isTy T) then
      left.modify (· - 1)
      if brk then return ← gen 2 T
      let some e' ← conv e T | left.modify (· + 1); return e
      return e'
  match e with
  | .app f a => if ← chance 1 2 then return .app (← rewr brk f left) (← rewr brk a left) else
                  let a' ← rewr brk a left; return .app (← rewr brk f left) a'
  | .lam n t b bi => withLocalDecl n bi t fun x => do mkLambdaFVars #[x] (← rewr brk (b.instantiate1 x) left)
  | .letE n t v b nd => do
      let v ← rewr brk v left
      withLetDecl n t v fun x => do
        let b ← rewr brk (b.instantiate1 x) left
        return .letE n t v (b.abstract #[x]) nd
  | .proj s i x => return .proj s i (← rewr brk x left)
  | _ => return e
where
  conv (e T : Expr) : G (Option Expr) := do
    match ← rnd 16 with
    | 13 | 14 => if !(← isTy T) then return none else return some (← kcast T e)
    | 0 => return some (.app (.lam `y T (.bvar 0) .default) e)
    | 1 => if let .forallE n A _ _ := T then return some (.lam n A (.app (e.liftLooseBVars 0 1) (.bvar 0)) .default) else return none
    | 2 => return ← unfoldDefinition? e
    | 3 => let e' ← whnfCore e; return if e' == e then none else some e'
    | 4 => if T.isAppOfArity `FZ.P 2 then return some (mkApp4 (c `FZ.P.mk) T.appFn!.appArg! T.appArg! (.proj `FZ.P 0 e) (.proj `FZ.P 1 e)) else return none
    | 5 => if T == U then return some (← gen 1 U) else return none
    | 6 => if T == c `FZ.p then return some (← gen 1 T) else return none
    | 7 => return some (.letE `z T e (.bvar 0) false)
    | 8 => -- a dead binder around it
      let A ← rndTy
      let a ← gen 1 A
      return some (.app (.lam `d A (e.liftLooseBVars 0 1) .default) a)
    | 9 => -- abstract a subterm
      let subs := e.foldlM (m := Id) (fun acc s => if s.hasLooseBVars || s.isSort then acc else acc.push s) #[] |>.run
      if subs.size == 0 then return none
      let s ← pick subs
      let ts ← try inferType s catch _ => return none
      if !(← isTy ts) then return none
      return some (.app (.lam `s ts (← kabstract e s) .default) s)
    | 10 => let e' := e.headBeta; return if e' == e then none else some e'
    | 11 => if (← isTy T) then return some (mkApp2 (c `FZ.idf) T e) else return none
    | _ => let r ← try whnf e catch _ => return none
           return if r == e then none else some r

/-- `x`, `y` for a K-cast; broken: often `fun _ => v` against `fun w => w`, `v` a variable in scope. -/
def sides (brk : Bool) : G (Expr × Expr × Expr) := do
  let (A, x, y) ← eqSides
  if !brk then return (A, x, y)
  if ← chance 2 3 then
    let mut cs := #[]
    for d in ← getLCtx do if (← pure (d.type == N || d.type == B || d.type == W || d.type == U || d.type == P N N)) then cs := cs.push d
    if cs.size > 0 then
      let d ← pick cs; let D := d.type
      let k := Expr.lam `w D d.toExpr .default; let i := Expr.lam `w D (.bvar 0) .default
      match ← rnd 4 with
      | 0 => return (arr D D, k, i)
      | 1 => return (arr D D, i, k)
      | 2 => return (arr D (arr D D), .lam `u D i .default, .lam `u D (.lam `w D (.bvar 1) .default) .default)
      | _ => return (arr D (arr D D), .lam `u D k .default, .lam `u D i .default)
  return (A, x, ← gen 2 A)
/-- A type whose own type reduces to `Type` only by rule K. -/
def tkT (brk : Bool) : G Expr := do
  let (A, x, y) ← sides brk
  return mkAppN (c (if ← chance 1 2 then `FZ.TK else `FZ.TKd)) #[A, x, y, mkApp3 (c `FZ.eqAx) A x y]
/-- A type with such types in it, under binders. -/
partial def tyWith (n : Nat) (brk : Bool) : G Expr := do
  if n == 0 then return ← tkT brk
  let A ← if ← chance 1 4 then tkT false else pick #[N, N, B, W, U, P N N, arr N N]
  let b ← withLocalDeclD `x A fun x => do mkForallFVars #[x] (← tyWith (n-1) brk)
  match ← rnd 8 with
  | 0 => return mkApp (c `FZ.idT) b
  | 1 => return P b N
  | 2 => return .letE `z N (← gen 1 N) (b.liftLooseBVars 0 1) false
  | _ => return b

/-- `T : Type` as a term that computes to it. -/
def wrapT (brk : Bool) (T : Expr) : G Expr := do
  let U' ← rndTy
  let T' := if (← isTy U') then U' else N
  match ← rnd 5 with
  | 0 => return mkApp (c `FZ.idT) T
  | 1 => return mkApp3 (c `FZ.selT) (c (if brk then `FZ.B.f else `FZ.B.t)) T T'
  | _ =>
    let (A, x, y) ← sides brk
    let h := mkApp3 (c `FZ.eqAx) A x y
    if ← chance 1 2 then return mkAppN (c `FZ.castT) #[A, x, y, h, T]
    return mkAppN (.const `Eq.rec [.succ l1, l1]) #[A, x, .lam `y A (.lam `h (mkApp3 (.const `Eq [l1]) A x (.bvar 0)) (.sort l1) .default) .default, T, y, h]
/-- Some types of `e` (binder domains, type arguments) wrapped, under binders. -/
partial def wrapDoms (brk : Bool) (e : Expr) (left : IO.Ref Nat) : G Expr := do
  if (← left.get) == 0 then return e
  let ty (t : Expr) : G Expr := do
    if (← chance 1 3) && (← isTy t) then left.modify (· - 1); return ← wrapT brk t
    wrapDoms brk t left
  match e with
  | .app f a => if (← chance 1 2) then return .app (← wrapDoms brk f left) (← ty' a left) else let a ← ty' a left; return .app (← wrapDoms brk f left) a
  | .lam n t b bi => let t' ← ty t; withLocalDecl n bi t fun x => do return .lam n t' ((← wrapDoms brk (b.instantiate1 x) left).abstract #[x]) bi
  | .forallE n t b bi => let t' ← ty t; withLocalDecl n bi t fun x => do return .forallE n t' ((← wrapDoms brk (b.instantiate1 x) left).abstract #[x]) bi
  | .letE n t v b nd => let t' ← ty t; let v ← wrapDoms brk v left; withLetDecl n t v fun x => do return .letE n t' v ((← wrapDoms brk (b.instantiate1 x) left).abstract #[x]) nd
  | .proj s i x => return .proj s i (← wrapDoms brk x left)
  | _ => return e
where ty' (a : Expr) (left : IO.Ref Nat) : G Expr := do
  if (← chance 1 3) && (← (try isTy a catch _ => pure false)) then left.modify (· - 1); return ← wrapT brk a
  wrapDoms brk a left

structure ExSt where
  names : Std.HashMap Name Nat
  nn : Nat
  lvls : Std.HashMap Level Nat := Std.HashMap.ofList [(.zero, 0)]
  nl : Nat
  exprs : Std.HashMap Expr Nat := {}
  ne : Nat
  out : Array String := #[]
abbrev Ex := StateM ExSt
partial def xName (n : Name) : Ex Nat := do
  if let some i := (← get).names[n]? then return i
  let body ← match n with
    | .anonymous => return 0
    | .str p s => do let p ← xName p; pure s!"\"str\":\{\"pre\":{p},\"str\":{(Json.str s).compress}}"
    | .num p i => do let p ← xName p; pure s!"\"num\":\{\"i\":{i},\"pre\":{p}}"
  modifyGet fun s => (s.nn, { s with nn := s.nn+1, names := s.names.insert n s.nn, out := s.out.push s!"\{\"in\":{s.nn},{body}}" })
partial def xLvl (l : Level) : Ex Nat := do
  if let some i := (← get).lvls[l]? then return i
  let body ← match l with
    | .succ a => do pure s!"\"succ\":{← xLvl a}"
    | _ => panic! "level"
  modifyGet fun s => (s.nl, { s with nl := s.nl+1, lvls := s.lvls.insert l s.nl, out := s.out.push s!"\{\"il\":{s.nl},{body}}" })
partial def xExpr (e : Expr) : Ex Nat := do
  if let some i := (← get).exprs[e]? then return i
  let mk (pre : String) (post : String := "") : Ex Nat := modifyGet fun s => (s.ne, { s with ne := s.ne+1, exprs := s.exprs.insert e s.ne, out := s.out.push ("{" ++ pre ++ s!"\"ie\":{s.ne}" ++ post ++ "}") })
  match e with
  | .bvar i => mk s!"\"bvar\":{i},"
  | .sort l => let l ← xLvl l; mk "" s!",\"sort\":{l}"
  | .const n us => let n ← xName n; let us ← us.mapM xLvl; mk s!"\"const\":\{\"name\":{n},\"us\":[{", ".intercalate (us.map toString)}]},"
  | .app f a => let f ← xExpr f; let a ← xExpr a; mk s!"\"app\":\{\"arg\":{a},\"fn\":{f}},"
  | .lam n t b _ => let n ← xName n; let t ← xExpr t; let b ← xExpr b; mk "" s!",\"lam\":\{\"binderInfo\":\"default\",\"body\":{b},\"name\":{n},\"type\":{t}}"
  | .forallE n t b _ => let n ← xName n; let t ← xExpr t; let b ← xExpr b; mk s!"\"forallE\":\{\"binderInfo\":\"default\",\"body\":{b},\"name\":{n},\"type\":{t}},"
  | .letE n t v b _ => let n ← xName n; let t ← xExpr t; let v ← xExpr v; let b ← xExpr b; mk "" s!",\"letE\":\{\"body\":{b},\"name\":{n},\"nondep\":false,\"type\":{t},\"value\":{v}}"
  | .lit (.natVal n) => mk "" s!",\"natVal\":\"{n}\""
  | .proj s i x => let s ← xName s; let x ← xExpr x; mk "" s!",\"proj\":\{\"idx\":{i},\"struct\":{x},\"typeName\":{s}}"
  | _ => panic! s!"expr {e}"
def xThm (n : Name) (t v : Expr) : Ex Unit := do
  let n ← xName n; let t ← xExpr t; let v ← xExpr v
  modify fun s => { s with out := s.out.push s!"\{\"thm\":\{\"all\":[{n}],\"levelParams\":[],\"name\":{n},\"type\":{t},\"value\":{v}}}" }

def loadPrefix (f : String) : IO (Array String × ExSt) := do
  let ls := (← IO.FS.lines f).filter (· != "")
  let mut names : Std.HashMap Nat Name := {}
  names := names.insert 0 .anonymous
  let mut nl := 1; let mut ne := 0; let mut nn := 0
  let mut lvls : Std.HashMap Level Nat := Std.HashMap.ofList [(.zero, 0)]
  for l in ls do
    let .ok j := Json.parse l | throw (IO.userError l)
    if let .ok i := j.getObjValAs? Nat "in" then
      nn := max nn (i+1)
      if let .ok s := j.getObjVal? "str" then
        let .ok p := s.getObjValAs? Nat "pre" | throw (IO.userError l)
        let .ok t := s.getObjValAs? String "str" | throw (IO.userError l)
        names := names.insert i (.str names[p]! t)
      if let .ok s := j.getObjVal? "num" then
        let .ok p := s.getObjValAs? Nat "pre" | throw (IO.userError l)
        let .ok t := s.getObjValAs? Nat "i" | throw (IO.userError l)
        names := names.insert i (.num names[p]! t)
    if let .ok i := j.getObjValAs? Nat "il" then
      nl := max nl (i+1)
      if let .ok 0 := j.getObjValAs? Nat "succ" then lvls := lvls.insert (.succ .zero) i
    if let .ok i := j.getObjValAs? Nat "ie" then ne := max ne (i+1)
  return (ls, { names := names.fold (fun m i n => m.insert n i) {}, nn, nl, lvls, ne })

structure Item where
  ty : Expr
  val : Expr
  ok : Bool

def mkItem (sz : Nat) : G (Option Item) := do
  let nctx ← rnd 4
  let rec go (k : Nat) (xs : Array Expr) : G (Option Item) := do
    if k > 0 then
      let A ← if ← chance 1 8 then pure (mkApp (c `FZ.V) (← gen 1 N)) else rndTy
      return ← withLocalDeclD `v A fun x => go (k-1) (xs.push x)
    let T ← rndTy
    if T == c `FZ.p then return none
    let a ← gen sz T
    let mut b := a
    if ← chance 1 12 then b ← gen sz T else
      for _ in [0 : 1 + (← rnd 5)] do b ← rewr false b (← IO.mkRef (1 + (← rnd 2)))
      if ← chance 2 5 then b ← rewr true b (← IO.mkRef 1)
    if a.hasMVar || b.hasMVar then return none
    let sm := fun (e : Expr) => e.replace fun | .mdata _ x => some x.consumeMData | _ => none
    let a := sm (sm a)
    b := sm (sm b)
    if (a.find? (·.isMData)).isSome || (b.find? (·.isMData)).isSome then return none
    let env ← getEnv
    if a == b then return none
    let (ty, v) ← match ← rnd 4 with
      | 0 | 1 => pure (mkApp3 (.const `Eq [l1]) T a b, mkApp2 (.const `Eq.refl [l1]) T (← if ← chance 1 2 then pure a else pure b))
      | 2 => let q := mkApp (c `FZ.Q) T
             pure (arr (.app q a) (.app q b), Expr.lam `h (.app q a) (.bvar 0) .default)
      | _ => if T == N then
               pure (mkApp (c `FZ.r) a, mkApp (c `FZ.hr) b)
             else pure (mkApp3 (.const `Eq [l1]) T b a, mkApp2 (.const `Eq.refl [l1]) T a)
    let kind ← rnd 5
    let mut ty := ty; let mut v := v
    if kind == 0 then -- a type to be checked, nothing else
      let t ← tyWith (← rnd 4) (← chance 1 2)
      ty := .app (c `FZ.Q1) t; v := .app (c `FZ.hQ1) t
    if kind == 1 then
      let t ← tkT (← chance 1 2)
      ty := arr t ty; v := .lam `k t v .default
    ty ← mkForallFVars xs ty
    v ← mkLambdaFVars xs v
    if ← chance 2 3 then
      let brk ← chance 1 4
      ty ← wrapDoms false ty (← IO.mkRef (1 + (← rnd 3)))
      v ← wrapDoms false v (← IO.mkRef (1 + (← rnd 3)))
      if brk then
        if ← chance 1 2 then ty ← wrapDoms true ty (← IO.mkRef 1) else v ← wrapDoms true v (← IO.mkRef 1)
    ty := sm (sm ty); v := sm (sm v)
    let okc := fun (e : Expr) => e.getUsedConstants.all fun n => n.getRoot == `FZ || #[`Nat, `Nat.add, `Nat.mul, `Nat.sub, `Nat.succ, `Nat.zero, `Nat.rec, `Eq, `Eq.refl, `Eq.rec].contains n
    if !okc ty || !okc v then return none
    if ty.hasFVar || v.hasFVar || ty.hasLooseBVars || v.hasLooseBVars then return none
    -- Lean's kernel on the theorem as a whole
    let ok := match Kernel.check env {} ty with
      | .ok s => match Kernel.whnf env {} s with
        | .ok s => if s == .sort .zero then match Kernel.check env {} v with
            | .ok t => match Kernel.isDefEq env {} t ty with | .ok r => some r | .error (.other _) => none | .error _ => none
            | .error .deepRecursion => none | .error .deterministicTimeout => none | .error _ => some false
          else some false
        | .error _ => none
      | .error .deepRecursion => none | .error .deterministicTimeout => none | .error _ => some false
    let some ok := ok | return none
    return some { ty, val := v, ok }
  go nctx #[]

def run (seed secs : Nat) (dir : String) : MetaM Unit := do
  let (pre, st0) ← loadPrefix "base.ndjson"
  let preS := "\n".intercalate pre.toList ++ "\n"
  let t0 ← IO.monoMsNow
  let mut g := mkStdGen seed
  let mut b := 0; let mut nT := 0; let mut nF := 0
  while (← IO.monoMsNow) - t0 < secs*1000 do
    let mut goods : Array Item := #[]; let mut bads : Array Item := #[]
    for i in [0:120] do
      let (r, g') ← (tryCatchRuntimeEx (withCurrHeartbeats <| mkItem (1 + i % 4)) fun _ => pure none).run g
      g := g'
      if let some it := r then if it.ok then goods := goods.push it else bads := bads.push it
    let its := (← (do -- interleaved: each false one after some true ones
      let mut out : Array Item := #[]; let mut bs := bads.toList
      for (x, k) in goods.toList.zipIdx do
        out := out.push x
        if k % 3 == 2 then if let y :: r := bs then out := out.push y; bs := r
      return out ++ bs.toArray : MetaM (Array Item)))
    let ((), s) := (its.zipIdx.forM fun ((it : Item), (k : Nat)) => xThm (.num (if it.ok then `t else `f) k) it.ty it.val).run st0
    IO.FS.writeFile s!"{dir}/s{seed}_b{b}.ndjson" (preS ++ "\n".intercalate s.out.toList ++ "\n")
    nT := nT + goods.size; nF := nF + bads.size; b := b + 1
  IO.println s!"seed {seed}: {b} batches, {nT} true, {nF} false"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot) ["."]
  enableInitializersExecution
  let env ← importModules #[{ module := `Lean }, { module := `FzBase }] {}
  let [s, t, d] := args | throw (IO.userError "seed secs dir")
  let ctx : Core.Context := { fileName := "g", fileMap := default, maxRecDepth := 4096, maxHeartbeats := 200000 }
  discard <| (run s.toNat! t.toNat! d).run' |>.toIO ctx { env }
