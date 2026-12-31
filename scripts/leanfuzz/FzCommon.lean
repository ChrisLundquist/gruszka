/- What the generators share: random choices, and the export format. -/
import Lean
open Lean Meta

abbrev G := StateRefT StdGen MetaM
def rnd (n : Nat) : G Nat := do let (k, g) := stdNext (← get); set g; return (k / 7) % (max n 1)
def pick [Inhabited α] (xs : Array α) : G α := do return xs[← rnd xs.size]!
def chance (n d : Nat) : G Bool := do return (← rnd d) < n

def c (n : Name) (us : List Level := []) : Expr := .const n us
def N := c `Nat
def l1 : Level := .succ .zero
def lit (n : Nat) : Expr := .lit (.natVal n)
def arr (a b : Expr) := Expr.forallE `x a b .default

/-- Lean's kernel on a declaration: the environment with it, or why not;
none when the kernel gave up, which says nothing. -/
def leanSays (env : Kernel.Environment) (d : Declaration) : Option (Except Kernel.Exception Kernel.Environment) :=
  match env.addDecl {} d with
  | .error .deepRecursion | .error .deterministicTimeout | .error .excessiveMemory | .error .interrupted => none
  | r => some r

/-- a declaration's lines in the ndjson export, after the ones there are -/
structure ExSt where
  names : Std.HashMap Name Nat
  nn : Nat
  lvls : Std.HashMap Level Nat := Std.HashMap.ofList [(.zero, 0)]
  nl : Nat
  exprs : Std.HashMap ExprStructEq Nat := {} -- with binder names and infos, which Lean's numNested depends on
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
def xBinder : BinderInfo → String
  | .default => "\"default\"" | .implicit => "\"implicit\"" | .strictImplicit => "\"strictImplicit\"" | .instImplicit => "\"instImplicit\""
partial def xExpr (e : Expr) : Ex Nat := do
  if let some i := (← get).exprs[(⟨e⟩ : ExprStructEq)]? then return i
  let mk (pre : String) (post : String := "") : Ex Nat := modifyGet fun s => (s.ne, { s with ne := s.ne+1, exprs := s.exprs.insert ⟨e⟩ s.ne, out := s.out.push ("{" ++ pre ++ s!"\"ie\":{s.ne}" ++ post ++ "}") })
  match e with
  | .bvar i => mk s!"\"bvar\":{i},"
  | .sort l => let l ← xLvl l; mk "" s!",\"sort\":{l}"
  | .const n us => let n ← xName n; let us ← us.mapM xLvl; mk s!"\"const\":\{\"name\":{n},\"us\":[{", ".intercalate (us.map toString)}]},"
  | .app f a => let f ← xExpr f; let a ← xExpr a; mk s!"\"app\":\{\"arg\":{a},\"fn\":{f}},"
  | .lam n t b bi => let n ← xName n; let t ← xExpr t; let b ← xExpr b; mk "" s!",\"lam\":\{\"binderInfo\":{xBinder bi},\"body\":{b},\"name\":{n},\"type\":{t}}"
  | .forallE n t b bi => let n ← xName n; let t ← xExpr t; let b ← xExpr b; mk s!"\"forallE\":\{\"binderInfo\":{xBinder bi},\"body\":{b},\"name\":{n},\"type\":{t}},"
  | .letE n t v b nd => let n ← xName n; let t ← xExpr t; let v ← xExpr v; let b ← xExpr b; mk "" s!",\"letE\":\{\"body\":{b},\"name\":{n},\"nondep\":{nd},\"type\":{t},\"value\":{v}}"
  | .lit (.natVal n) => mk "" s!",\"natVal\":\"{n}\""
  | .proj s i x => let s ← xName s; let x ← xExpr x; mk "" s!",\"proj\":\{\"idx\":{i},\"struct\":{x},\"typeName\":{s}}"
  | _ => panic! s!"expr {e}"
def xThm (n : Name) (t v : Expr) : Ex Unit := do
  let n ← xName n; let t ← xExpr t; let v ← xExpr v
  modify fun s => { s with out := s.out.push s!"\{\"thm\":\{\"all\":[{n}],\"levelParams\":[],\"name\":{n},\"type\":{t},\"value\":{v}}}" }

/-- the lines of the export `f`, and the state to go on from them -/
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
def writeAfter (out : String) (pre : Array String) (s : ExSt) : IO Unit :=
  IO.FS.writeFile out ("\n".intercalate (pre ++ s.out).toList ++ "\n")
