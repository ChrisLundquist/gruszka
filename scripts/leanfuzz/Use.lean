import Lean
open Lean Meta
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


abbrev St := Array (Expr × Expr)
def natE := Expr.const `Nat []
def lit (n : Nat) := Expr.lit (.natVal n)
def eqE (u : Level) (A a b : Expr) := mkApp3 (.const `Eq [u]) A a b
def reflE (u : Level) (A a : Expr) := mkApp2 (.const `Eq.refl [u]) A a
def l1 : Level := .succ .zero

/-- instantiate the leading Pis of `ty` -/
def instPi (ty : Expr) (as : Array Expr) : MetaM Expr := do
  let mut t := ty
  for a in as do
    let .forallE _ _ b _ := (← whnf t) | throwError "pi"
    t := b.instantiate1 a
  return t

def add (r : IO.Ref St) (fvs : Array Expr) (u : Level) (A a b : Expr) : MetaM Unit := do
  let ty ← mkForallFVars fvs (eqE u A a b)
  let v ← mkLambdaFVars fvs (reflE u A a)
  r.modify (·.push (ty, v))

def stmts (r : IO.Ref St) (tn : Name) (k : Nat) : MetaM Unit := do
  let .inductInfo ti ← getConstInfo tn | return
  forallTelescopeReducing ti.type fun xs s => do
    let .sort u ← whnf s | return
    let np := ti.numParams
    let ps := xs[0:np].toArray; let is := xs[np:].toArray
    let T := mkAppN (.const tn []) xs
    let go (is : Array Expr) (ifv : Array Expr) (T : Expr) : MetaM Unit := withLocalDeclD `x T fun x => withLocalDeclD `y T fun y => do
      let fv := ps ++ ifv
      add r (fv ++ #[x, y]) u T x y
      withLocalDeclD `f (← mkArrow T natE) fun f => add r (fv ++ #[f, x, y]) l1 natE (.app f x) (.app f y)
      let cs := ti.ctors.toArray
      let nf ← cs.mapM fun c => return (← getConstInfoCtor c).numFields
      for i in [0:(nf.getD 0 0) + 1] do
        add r (fv ++ #[x]) l1 natE (.proj tn i x) (.proj tn i x)
      let etaOf (c : Name) (n : Nat) (x : Expr) := mkAppN (.const c []) (ps ++ (Array.range n).map fun i => Expr.proj tn i x)
      if cs.size > 0 then
        let e := etaOf cs[0]! nf[0]! x
        add r (fv ++ #[x]) u T x e
        add r (fv ++ #[x]) u T e x
        withLocalDeclD `f (← mkArrow T natE) fun f => add r (fv ++ #[f, x]) l1 natE (.app f x) (.app f e)
        -- the same fields, another variable at one place
        if nf[0]! > 0 then
          let j := k % nf[0]!
          let e2 := mkAppN (.const cs[0]! []) (ps ++ (Array.range nf[0]!).map fun i => Expr.proj tn i (if i == j then y else x))
          add r (fv ++ #[x, y]) u T x e2
      -- recursor
      let .recInfo ri ← getConstInfo (tn ++ `rec) | return
      unless ri.levelParams.length > ti.levelParams.length do return
      let rc := Expr.const (tn ++ `rec) [l1]
      let mut acc := rc; for p in ps do acc := .app acc p
      let mut rty ← instPi (ri.type.instantiateLevelParams ri.levelParams [l1]) ps
      for _ in [0:ri.numMotives] do
        let .forallE _ mt b _ := (← whnf rty) | throwError "motive"
        let m ← forallTelescopeReducing mt fun ys _ => mkLambdaFVars ys natE
        acc := .app acc m; rty := b.instantiate1 m
      let mut mins := #[]
      for q in [0:ri.numMinors] do
        let .forallE _ mt b _ := (← whnf rty) | throwError "minor"
        let m ← forallTelescopeReducing mt fun ys _ => do
          let mut v := lit (q + 3)
          for z in ys do
            let zt ← whnf (← inferType z)
            if zt.isConstOf `Nat && (k + q) % 3 != 0 then v := if (k + q) % 3 == 1 then .app (.const `Nat.succ []) z else z
          mkLambdaFVars ys v
        mins := mins.push m; acc := .app acc m; rty := b.instantiate1 m
      let recAt (is : Array Expr) (x : Expr) := .app (mkAppN acc is) x
      -- this type's minors: found by the constructor's rule
      for z in [x, y] do for v in [lit 3, lit 4, lit 5] do add r (fv ++ #[z]) l1 natE (recAt is z) v
      add r (fv ++ #[x, y]) l1 natE (recAt is x) (recAt is y)
      if cs.size > 0 && nf[0]! > 0 then
        for i in [0:nf[0]!] do
          add r (fv ++ #[x]) l1 natE (recAt is x) (.proj tn i x)
          add r (fv ++ #[x]) l1 natE (recAt is x) (.app (.const `Nat.succ []) (.proj tn i x))
      if cs.size > 0 then add r (fv ++ #[x]) l1 natE (recAt is x) (recAt is (etaOf cs[0]! nf[0]! x))
      for c in cs do
        let cty ← instPi (← getConstInfo c).type ps
        forallTelescopeReducing cty fun fs res => do
          let cv := mkAppN (.const c []) (ps ++ fs)
          let is' := res.getAppArgs[np:].toArray
          let fv := ps ++ fs
          for rule in ri.rules do if rule.ctor == c then
            let rhs := (mkAppN (rule.rhs.instantiateLevelParams ri.levelParams [l1]) (acc.getAppArgs ++ fs)).headBeta
            add r fv l1 natE (recAt is' cv) rhs
          for v in [lit 3, lit 4] do add r fv l1 natE (recAt is' cv) v
          for i in [0:fs.size] do
            let ft ← inferType fs[i]!
            if let some l ← try (some <$> getLevel ft) catch _ => pure none then
              add r fv l ft (.proj tn i cv) fs[i]!
              add r fv l1 natE (recAt is' cv) fs[i]!
          withLocalDeclD `h (mkAppN (.const tn []) (ps ++ is')) fun h => do
            add r (fv ++ #[h]) l1 natE (recAt is' h) (recAt is' cv)
            add r (fv ++ #[h]) u (← inferType h) h cv
    try go is is T catch _ => pure ()
    -- indices fixed to numerals
    if is.size > 0 && (← is.allM fun i => return (← inferType i).isConstOf `Nat) then
      let ls := (Array.range is.size).map fun i => lit ((k / (i+1)) % 3)
      try go ls #[] (mkAppN (.const tn []) (ps ++ ls)) catch _ => pure ()

def run (seed : Nat) (names : Array Name) (f out : String) : MetaM Unit := do
  let (pre, st0) ← loadPrefix f
  let r ← IO.mkRef #[]
  for (n, k) in names.zipIdx do
    tryCatchRuntimeEx (withCurrHeartbeats (stmts r n (seed + k))) fun e => do IO.println s!"skip {n}: {← e.toMessageData.toString}"
  let mut st := st0; let mut nT := 0; let mut nF := 0; let mut k := 0
  let env := (← getEnv).toKernelEnv
  let mut seen : Std.HashSet (Expr × Expr) := {}
  for (ty, v) in ← r.get do
    if ty.hasFVar || v.hasFVar || seen.contains (ty, v) then continue
    seen := seen.insert (ty, v)
    let ok := match env.addDecl {} (.thmDecl { name := `zz, levelParams := [], type := ty, value := v }) with | .ok _ => true | .error _ => false
    let ((), s) := (xThm (.num (if ok then `t else `f) k) ty v).run st
    st := s; k := k + 1
    if ok then nT := nT + 1 else nF := nF + 1
  IO.FS.writeFile out ("\n".intercalate pre.toList ++ "\n" ++ "\n".intercalate st.out.toList ++ "\n")
  IO.println s!"seed {seed}: {names.size} types, {nT} true, {nF} false"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot) ["."]
  enableInitializersExecution
  let [s, m] := args | throw (IO.userError "seed module")
  let env ← importModules #[{ module := `Init }, { module := m.toName }] {}
  let ns := ((← IO.FS.readFile (m ++ ".names")).splitOn " ").toArray.map String.toName
  let ctx : Core.Context := { fileName := "g", fileMap := default, maxRecDepth := 4096, maxHeartbeats := 200000 }
  discard <| (run s.toNat! ns (m ++ ".ndjson") (m ++ "u.ndjson")).run' |>.toIO ctx { env }
