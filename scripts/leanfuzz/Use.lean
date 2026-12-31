/- What Lean computes with the types of a module, true and false: eta, K,
projections, recursors.
  Use.lean SEED NAME    the types NAME.names of NAME.olean, exported as
                        NAME.ndjson: NAMEu.ndjson, that with theorems t.*
                        (true in Lean) and f.* (false) -/
import FzCommon
open Lean Meta

abbrev St := Array (Expr × Expr)
def eqE (u : Level) (A a b : Expr) := mkApp3 (.const `Eq [u]) A a b
def reflE (u : Level) (A a : Expr) := mkApp2 (.const `Eq.refl [u]) A a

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
      withLocalDeclD `f (← mkArrow T N) fun f => add r (fv ++ #[f, x, y]) l1 N (.app f x) (.app f y)
      let cs := ti.ctors.toArray
      let nf ← cs.mapM fun c => return (← getConstInfoCtor c).numFields
      for i in [0:(nf.getD 0 0) + 1] do
        add r (fv ++ #[x]) l1 N (.proj tn i x) (.proj tn i x)
      let etaOf (c : Name) (n : Nat) (x : Expr) := mkAppN (.const c []) (ps ++ (Array.range n).map fun i => Expr.proj tn i x)
      if cs.size > 0 then
        let e := etaOf cs[0]! nf[0]! x
        add r (fv ++ #[x]) u T x e
        add r (fv ++ #[x]) u T e x
        withLocalDeclD `f (← mkArrow T N) fun f => add r (fv ++ #[f, x]) l1 N (.app f x) (.app f e)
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
        let m ← forallTelescopeReducing mt fun ys _ => mkLambdaFVars ys N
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
      for z in [x, y] do for v in [lit 3, lit 4, lit 5] do add r (fv ++ #[z]) l1 N (recAt is z) v
      add r (fv ++ #[x, y]) l1 N (recAt is x) (recAt is y)
      if cs.size > 0 && nf[0]! > 0 then
        for i in [0:nf[0]!] do
          add r (fv ++ #[x]) l1 N (recAt is x) (.proj tn i x)
          add r (fv ++ #[x]) l1 N (recAt is x) (.app (.const `Nat.succ []) (.proj tn i x))
      if cs.size > 0 then add r (fv ++ #[x]) l1 N (recAt is x) (recAt is (etaOf cs[0]! nf[0]! x))
      for c in cs do
        let cty ← instPi (← getConstInfo c).type ps
        forallTelescopeReducing cty fun fs res => do
          let cv := mkAppN (.const c []) (ps ++ fs)
          let is' := res.getAppArgs[np:].toArray
          let fv := ps ++ fs
          for rule in ri.rules do if rule.ctor == c then
            let rhs := (mkAppN (rule.rhs.instantiateLevelParams ri.levelParams [l1]) (acc.getAppArgs ++ fs)).headBeta
            add r fv l1 N (recAt is' cv) rhs
          for v in [lit 3, lit 4] do add r fv l1 N (recAt is' cv) v
          for i in [0:fs.size] do
            let ft ← inferType fs[i]!
            if let some l ← try (some <$> getLevel ft) catch _ => pure none then
              add r fv l ft (.proj tn i cv) fs[i]!
              add r fv l1 N (recAt is' cv) fs[i]!
          withLocalDeclD `h (mkAppN (.const tn []) (ps ++ is')) fun h => do
            add r (fv ++ #[h]) l1 N (recAt is' h) (recAt is' cv)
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
    let some r := leanSays env (.thmDecl { name := `zz, levelParams := [], type := ty, value := v }) | continue
    let ok := r matches .ok _
    let ((), s) := (xThm (.num (if ok then `t else `f) k) ty v).run st
    st := s; k := k + 1
    if ok then nT := nT + 1 else nF := nF + 1
  writeAfter out pre st
  IO.println s!"made {nT} true, {nF} false"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot) ["."]
  enableInitializersExecution
  let [s, m] := args | throw (IO.userError "SEED NAME")
  let env ← importModules #[{ module := `Init }, { module := m.toName }] {}
  let ns := ((← IO.FS.readFile (m ++ ".names")).splitOn " ").toArray.map String.toName
  let ctx : Core.Context := { fileName := "g", fileMap := default, maxRecDepth := 4096, maxHeartbeats := 200000 }
  discard <| (run s.toNat! ns (m ++ ".ndjson") (m ++ "u.ndjson")).run' |>.toIO ctx { env }
