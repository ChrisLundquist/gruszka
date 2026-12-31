import Lean
import FzBase
open Lean Meta
abbrev G := StateRefT StdGen MetaM
def rnd (n : Nat) : G Nat := do let (k, g) := stdNext (← get); set g; return (k / 7) % (max n 1)
def chance (n d : Nat) : G Bool := do return (← rnd d) < n
def pick [Inhabited α] (xs : Array α) : G α := do return xs[← rnd xs.size]!
def c (n : Name) (us : List Level := []) : Expr := .const n us
def N := c `Nat
def l1 : Level := .succ .zero
def arr (a b : Expr) := Expr.forallE `x a b .default

/-- occurrences of the block: `self i args` builds one for given index terms -/
partial def recTy (self : G Expr) (d : Nat) : G Expr := do
  if d == 0 then return ← self
  let inner := recTy self (d-1)
  let z (x : Expr) : Expr := x
  let fam : G Expr := do
    match ← rnd 9 with
    | 0 | 1 | 2 => return c `List [.zero]
    | 3 => return c `Option [.zero]
    | 4 => return .app (c `Prod [.zero, .zero]) (← if ← chance 1 2 then pure N else inner)
    | 5 => return .lam `u (.sort l1) (.app (c `List [.zero]) (.bvar 0)) .default
    | 6 => return .app (c `FZ.HB) (c (if ← chance 1 2 then `List else `Option) [.zero])
    | 7 => return .app (c `FZ.CC) (c `List [.zero])
    | _ => return c (if ← chance 1 2 then `FZ.Idn else `FZ.Rose)
  if ← chance 1 3 then
    return mkApp2 (c (← pick #[`FZ.DA, `FZ.DB, `FZ.DC, `FZ.DD, `FZ.DE, `FZ.DF, `FZ.DG, `FZ.DH, `FZ.DI, `FZ.DJ, `FZ.DK])) (← fam) (← inner)
  if ← chance 1 2 then
    match ← rnd 15 with
    | 0 => return mkApp3 (c `FZ.C2) (c `Prod [.zero, .zero]) (← inner) (← inner)
    | 1 => return mkApp3 (c `FZ.C2) (c `FZ.Fn) N (← inner)
    | 2 => return mkApp2 (c `FZ.CC) (← fam) (← inner)
    | 3 => return mkApp3 (c `FZ.CD) (← fam) (← fam) (← inner)
    | 4 => return mkApp2 (c `FZ.CL) (← fam) (← inner)
    | 5 => return mkApp2 (c `FZ.CM) (← fam) (← inner)
    | 6 => return mkApp2 (c `FZ.CN) (← fam) (← inner)
    | 7 => return mkApp2 (c `FZ.CO) (← fam) (← inner)
    | 8 => return mkApp2 (c `FZ.CP) (← fam) (← inner)
    | 9 => return mkApp2 (c `FZ.CQ) (← fam) (← inner)
    | 10 => return mkApp2 (c `FZ.CR) (c (if ← chance 1 2 then `FZ.Vec else `FZ.Two)) (← inner)
    | 11 => return .app (c `FZ.CS) (.app (c `FZ.Vec) (← inner))
    | 12 => return mkApp2 (c `FZ.CT) (← fam) (← inner)
    | 13 => return mkApp3 (c `FZ.CU) (c (if ← chance 1 2 then `FZ.HB else `FZ.CC)) (← fam) (← inner)
    | _ => return mkApp2 (c `FZ.HB) (← fam) (← inner)
  if ← chance 1 2 then
    match ← rnd 18 with
    | 0 => return mkApp2 (c `FZ.Vec) (← inner) (.lit (.natVal (← rnd 3)))
    | 1 => return mkApp2 (c `FZ.Ph) N (.lit (.natVal 1))
    | 2 => return .app (c `FZ.HO) (.lam `u (.sort l1) (z (← inner)) .default)
    | 3 => return .app (c `FZ.HO) (c (if ← chance 1 2 then `FZ.Idn else `FZ.Rose))
    | 4 => return mkApp2 (c `FZ.HB) (.lam `u (.sort l1) (.bvar 0) .default) (← inner)
    | 5 => return mkApp2 (c `FZ.HB) (if ← chance 1 2 then c `List [.zero] else c `FZ.Idn) (← inner)
    | 6 => return mkApp2 (c `FZ.Fn) N (← inner)
    | 7 => return mkApp2 (c `FZ.Fn) (← inner) N
    | 8 => return .app (c `FZ.Neg) (← inner)
    | 9 => return .app (c `FZ.Rose) (← inner)
    | 10 => return .app (c `FZ.PW) (← inner)
    | 11 => return mkApp2 (c `FZ.Dep) N (.lam `u N (← inner) .default)
    | 12 => return mkApp2 (c `FZ.Dep) (← inner) (.lam `u (← inner) N .default)
    | 13 => return mkApp2 (c `FZ.Two) (← inner) (.lit (.natVal (← rnd 2)))
    | 14 => return .app (c `FZ.Idn) (← inner)
    | 15 => return .app (c `FZ.Lst) (← inner)
    | 16 => return .app (.lam `u (.sort l1) (.app (c `List [.zero]) (.bvar 0)) .default) (← inner)
    | _ => return .letE `u (.sort l1) (← inner) (.app (c `List [.zero]) (.bvar 0)) false
  match ← rnd 12 with
  | 0 | 1 | 2 => self
  | 3 => return .app (c `List [.zero]) (← recTy self (d-1))
  | 4 => return .app (c `Option [.zero]) (← recTy self (d-1))
  | 5 => return mkApp2 (c `Prod [.zero, .zero]) (← recTy self (d-1)) (← if ← chance 1 2 then recTy self (d-1) else pure N)
  | 6 => return arr N (← recTy self (d-1))
  | 7 => return arr (c `FZ.B) (← recTy self (d-1))
  | 8 => return .app (c `Array [.zero]) (← recTy self (d-1))
  | 9 => return mkApp2 (c `FZ.P) N (← recTy self (d-1))
  | 10 => return mkApp2 (c `Sum [.zero, .zero]) (← recTy self (d-1)) N
  | _ => return .app (c `List [.zero]) (arr N (← recTy self (d-1)))

partial def mkInd (nm : Name) : G Declaration := do
  let small := nm.toString.startsWith "S"
  let nTy := if ← chance 1 (if small then 12 else 4) then 2 else 1
  let prop ← chance 1 (if small then 3 else 5)
  let nP ← rnd (if small then 2 else 3)
  let poly ← chance 1 3 -- first parameter a type
  let large ← chance 2 3
  let imp := prop
  let sortL : Level := if prop then .zero else l1
  let pTys : Array Expr := (Array.range nP).map fun i => if i == 0 && poly then .sort l1 else N
  let nm' := fun (t : Nat) => nm.str s!"T{t}"
  let idx ← (Array.range nTy).mapM fun _ => do if small && (← chance 2 3) then return 0 else return ← rnd 3 -- all indices are Nat
  let rec ps (i : Nat) (xs : Array Expr) (k : Array Expr → G Expr) : G Expr := do
    if h : i < pTys.size then withLocalDeclD (Name.mkSimple s!"p{i}") pTys[i] fun x => do mkForallFVars #[x] (← ps (i+1) (xs.push x) k)
    else k xs
  let natT (xs : Array Expr) : G Expr := do
    let mut o := #[]
    for x in xs do if (← inferType x) == N then o := o.push x
    match ← rnd 4 with
    | 0 => return .lit (.natVal (← rnd 3))
    | 1 => if o.size > 0 then return .app (c `Nat.succ) (← pick o) else return .lit (.natVal 0)
    | 2 => if o.size > 0 then return mkApp2 (c `Nat.add) (← pick o) (.lit (.natVal 1)) else return .lit (.natVal 1)
    | _ => if o.size > 0 then pick o else return .app (c `FZ.fN) (.lit (.natVal 1))
  let mut types := []
  for t in [0:nTy] do
    let ty ← ps 0 #[] fun _ => return (List.range idx[t]!).foldl (fun b _ => arr N b) (.sort sortL)
    let nC ← if small && (← chance 7 8) then pure 1 else rnd 4
    let mut ctors := []
    for j in [0:nC] do
      let cty ← ps 0 #[] fun pv => do
        let selfOf (xs : Array Expr) : G Expr := do
          let u ← rnd nTy
          let mut e := mkAppN (c (nm' u)) pv
          for _ in [0:idx[u]!] do e := .app e (← natT xs)
          return e
        let nF ← rnd 4
        let rec fs (i : Nat) (xs : Array Expr) : G Expr := do
          if i == 0 then
            let mut e := mkAppN (c (nm' t)) pv
            for _ in [0:idx[t]!] do e := .app e (← natT xs)
            return e
          -- a field of a type made before, structure in structure
          let prev : Option Expr ← do
            if !small || !(← chance 2 5) then pure none else
              let s := ((nm.toString.splitOn "_").getD 1 "0").toNat!
              let mut r := none
              for _ in [0:6] do
                let q := Name.mkSimple s!"{(nm.toString.splitOn "_").getD 0 "S"}_{← rnd (max s 1)}" |>.str "T0"
                if let some (.inductInfo i) := (← getEnv).find? q then
                  if i.type == .sort l1 || i.type == .sort .zero then r := some (c q); break
                  if i.type == .forallE `p0 N (.sort l1) .default then r := some (.app (c q) (← natT xs)); break
              pure r
          let d ← if let some p := prev then pure p else match ← rnd (if small then 6 else 9) with
            | 0 | 1 => pure N
            | 2 => if poly && nP > 0 then pure pv[0]! else pure (c `FZ.B)
            | 3 => pure (.app (c `FZ.r) (← natT xs))
            | 4 => pure (mkApp3 (c `Eq [l1]) N (← natT xs) (← natT xs))
            | _ => if prop then (if ← chance 1 3 then return ← withLocalDeclD `f (arr N (← selfOf xs)) fun x => do mkForallFVars #[x] (← fs (i-1) xs) else selfOf xs) else recTy (selfOf xs) (← rnd 3)
          withLocalDeclD (Name.mkSimple s!"f{i}") d fun x => do mkForallFVars #[x] (← fs (i-1) (xs.push x))
        fs nF pv
      ctors := ctors ++ [{ name := (nm' t).str s!"c{j}", type := cty : Constructor }]
    let one := nC == 1
    types := types ++ [{ name := nm' t, type := ty, ctors, isImpredicative := (← if ← chance 1 12 then pure imp else pure imp), isK := (← if one && prop then chance 1 8 else pure false), hasProjections := (← if one then chance 1 8 else pure false), hasEta := (← pure false), hasLargeElim := (← if !prop then chance 39 40 else if nC ≤ 1 then chance 1 4 else pure false) : InductiveType }]
  return .inductDecl [] nP types false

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


partial def piCount : Expr → Nat | .forallE _ _ b _ => piCount b + 1 | _ => 0
def xInd (d : Declaration) : Ex Unit := do
  let .inductDecl _ nP ts _ := d | return
  let all ← ts.mapM fun t => xName t.name
  let alls := ", ".intercalate (all.map toString)
  let mut cs := []; let mut tys := []
  for t in ts do
    let ti ← xName t.name
    let mut cis := []; let mut k := 0
    for ct in t.ctors do
      let ci ← xName ct.name; let ty ← xExpr ct.type
      cis := cis ++ [toString ci]
      cs := cs ++ [s!"\{\"cidx\":{k},\"induct\":{ti},\"isUnsafe\":false,\"levelParams\":[],\"name\":{ci},\"numFields\":{piCount ct.type - nP},\"numParams\":{nP},\"type\":{ty}}"]
      k := k + 1
    let ty ← xExpr t.type
    tys := tys ++ [s!"\{\"all\":[{alls}],\"ctors\":[{", ".intercalate cis}],\"hasEta\":{t.hasEta},\"hasLargeElim\":{t.hasLargeElim},\"hasProjections\":{t.hasProjections},\"isImpredicative\":{t.isImpredicative},\"isK\":{t.isK},\"isRec\":false,\"isUnsafe\":false,\"levelParams\":[],\"name\":{ti},\"numIndices\":{piCount t.type - nP},\"numNested\":0,\"numParams\":{nP},\"type\":{ty}}"]
  modify fun s => { s with out := s.out.push s!"\{\"inductive\":\{\"ctors\":[{", ".intercalate cs}],\"recs\":[],\"types\":[{", ".intercalate tys}]}}" }

def runBad (seed n : Nat) (out : String) : CoreM Unit := do
  let (pre, st0) ← loadPrefix "base.ndjson"
  let mut g := mkStdGen seed; let mut ds : Array Declaration := #[]; let mut ok := 0
  let mut errs := ""
  for i in [0:n] do
    let nm := Name.mkSimple s!"X{i}"
    let (d, g') ← ((mkInd nm).run g).run'
    g := g'
    -- one step away from a valid one now and then
    match (← getEnv).toKernelEnv.addDecl {} d with
    | .ok _ => ok := ok + 1; ds := ds.push d
    | .error e => ds := ds.push d; errs := errs ++ s!"{nm}\t{(((← (e.toMessageData {}).toString).replace "\n" " ").take 150)}\n"
  let ((), s) := (ds.forM xInd).run st0
  IO.FS.writeFile (out ++ ".ndjson") ("\n".intercalate pre.toList ++ "\n" ++ "\n".intercalate s.out.toList ++ "\n")
  IO.FS.writeFile (out ++ ".errs") errs
  IO.println s!"seed {seed}: {ok} valid, {n-ok} invalid"

def run (seed n : Nat) (out : String) : CoreM Unit := do
  let mut g := mkStdGen seed
  let mut ok := 0; let mut bad := 0
  let mut names : Array Name := #[]
  let mut errs : Std.HashMap String Nat := {}
  for i in [0:n] do
    let nm := Name.mkSimple s!"{if out.startsWith "S" then "S" else "I"}{seed}_{i}"
    let mut d : Declaration := .quotDecl
    for _ in [0:12] do
      let (d', g') ← ((mkInd nm).run g).run'
      g := g'; d := d'
      if let .ok _ := (← getEnv).toKernelEnv.addDecl {} d then break
    if let .inductDecl lps np ts u := d then
      for _ in [0:6] do
        let mut ts' := []
        for t in ts do
          let (a, g1) := randNat g 0 1; let (b, g2) := randNat g1 0 1; let (c', g3) := randNat g2 0 2; let (e, g4) := randNat g3 0 3
          g := g4
          ts' := ts' ++ [{ t with isK := a == 1 && t.isImpredicative, hasProjections := b == 1, hasEta := b == 1 && c' > 0, hasLargeElim := e > 0 }]
        let d' := Declaration.inductDecl lps np ts' u
        if let .ok _ := (← getEnv).toKernelEnv.addDecl {} d' then d := d'; break
    match (← getEnv).toKernelEnv.addDecl {} d with
    | .ok _ =>
      try
        addDecl d
        ok := ok + 1
        let .inductDecl _ _ ts _ := d | continue
        for t in ts do names := names.push t.name
      catch _ => pure ()
    | .error e =>
      bad := bad + 1
      let s := (((← (e.toMessageData {}).toString).take 40).toString)
      errs := errs.insert s (errs.getD s 0 + 1)
  writeModule (← getEnv) (out ++ ".olean")
  IO.FS.writeFile (out ++ ".names") (" ".intercalate (names.map toString).toList)
  IO.println s!"seed {seed}: {ok} valid inductives, {bad} invalid {errs.toList}"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot) ["."]
  enableInitializersExecution
  let [s, n, o] := args | throw (IO.userError "seed n out")
  let env ← importModules #[{ module := `Lean }, { module := `FzBase }] {}
  let env2 ← importModules #[{ module := `Init }, { module := `FzBase }] {}
  let _ := env
  let act := if o.startsWith "bad" then runBad else run
  discard <| (act s.toNat! n.toNat! o).toIO { fileName := "g", fileMap := default, maxHeartbeats := 0 } { env := env2.setMainModule (Name.mkSimple o) }
