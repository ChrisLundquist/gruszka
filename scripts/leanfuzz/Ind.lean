/- Random inductive types: mutual, indexed, nested in the containers of
FzBase.lean, with the flags of lean4export 3.2.
  Ind.lean SEED N bad    N types, valid or not: bad.ndjson, without recursors,
                         and Lean's verdicts in bad.txt
  Ind.lean SEED N NAME   up to N valid ones as the module NAME (NAME.olean,
                         NAME.names), for leanexport and Use.lean -/
import FzCommon
open Lean Meta

/-- made of `Type`, `Prop`, `Nat` and arrows alone -/
partial def isKind : Expr → Bool
  | .forallE _ a b _ => isKind a && isKind b
  | e => e == .sort l1 || e == .sort .zero || e == N
/-- The containers: the type formers of FzBase.lean whose type is a kind, and
some of Lean's (more often), with their types. -/
def containers (ill : Bool) : MetaM (Array (Expr × Expr)) := do
  let env ← getEnv
  let ours := env.constants.fold (init := #[]) fun a n i =>
    if (`FZ).isPrefixOf n && (ill || !n.getString!.startsWith "Ill") && (i.isInductive || i.isDefinition) then a.push n else a
  let leans := #[``List, ``Option, ``Array, ``Prod, ``Sum, ``And, ``Or].flatMap (Array.replicate 5)
  return (leans ++ ours.qsort Name.lt).filterMap fun n => do
    let i ← env.find? n
    let us := i.levelParams.map fun _ => Level.zero
    let t := (i.instantiateTypeLevelParams us).replaceLevel fun l => some l.normalize
    if isKind t && t.getForallBody.isSort then some (.const n us, t) else none
abbrev GT := ReaderT (Array (Expr × Expr)) G

/-- what a field may be made of -/
structure Block where
  prop : Bool       -- the block lives in Prop
  self : G Expr     -- an occurrence of it
  nat : G Expr      -- a number
/-- the arguments that make a `K` of a `t` -/
def argsFor (K t : Expr) : Option (List Expr) :=
  if t == K then some [] else match t with
    | .forallE _ a b _ => (a :: ·) <$> argsFor K b
    | _ => none
/-- the domains of the Pis of `t` that mention no variable of theirs -/
def closedDoms : Expr → Array Expr
  | .forallE _ a b _ => (if a.hasLooseBVars then #[] else #[a]) ++ closedDoms b
  | _ => #[]
/-- a constructor's field in the place of its container `e` -/
def opened (e : Expr) : G Expr := do
  let some (.inductInfo i) := (← getEnv).find? e.getAppFn.constName! | return e
  if i.numIndices > 0 || i.ctors.isEmpty then return e
  let k ← getConstInfo (← pick i.ctors.toArray)
  let t ← instantiateForall (k.instantiateTypeLevelParams e.getAppFn.constLevels!) e.getAppArgs
  let ds := (closedDoms t).filter fun a => a.isApp || a.isForall || a.isLet
  if ds.isEmpty then return e else pick ds
def idle (prop : Bool) : Expr := if prop then c `FZ.p else N
/-- A random term of the kind `K`, `d` containers deep, occurrences of the
block at its ends. -/
partial def gen (b : Block) (d : Nat) (K : Expr) : GT Expr := do
  if K == N then return ← b.nat
  let sub := gen b (d-1)
  -- Lean tells two nested occurrences apart by these too
  let u ← pick #[`u, `u, `v]; let bi := if ← chance 1 8 then BinderInfo.implicit else .default
  if let .forallE _ a r _ := K then
    let k ← rnd 8
    if d == 0 || k == 0 then return .lam u a (← if a == r && (← chance 1 2) then pure (.bvar 0) else gen b d r) bi
    if k == 1 then return .lam u a (.app (← sub K) (.bvar 0)) bi
  else
    let prop := K.isProp
    if d == 0 then return ← if prop != b.prop || (← chance 1 4) then pure (idle prop) else b.self
    let list (u : Expr) := .app (if prop then c `FZ.PL else c ``List [.zero]) u
    match ← rnd 20 with
    | 0 | 1 => return arr N (← sub K)
    | 2 => return arr (c `FZ.B) (← sub K)
    | 3 => return .letE u K (← sub K) (list (.bvar 0)) (← chance 1 4)
    | 4 => return .app (.lam u K (list (.bvar 0)) bi) (← sub K)
    | 5 => if !prop then
        let t ← sub K
        return ← pick #[mkApp2 (c `FZ.Dep) N (.lam `n N t .default), mkApp2 (c `FZ.Dep) t (.lam `x t N .default), mkApp2 (c `FZ.Ph) N (lit 1)]
    | _ => pure ()
  let (f, as) ← pick ((← read).filterMap fun (f, t) => (f, ·) <$> argsFor K t)
  let np := if let some (.inductInfo i) := (← getEnv).find? f.constName! then i.numParams else as.length
  let mut e := f
  for (a, i) in as.zipIdx do -- an index seldom mentions the block
    e := .app e (← if i ≥ np && (← chance 3 4) then gen { b with self := pure (idle b.prop) } (d-1) a else sub a)
  if K.isSort && (← chance 1 5) then opened e else return e

/-- `T0`, `T1` in the namespace `nm`; an `S` block is small, with types made
before it (structures in structures) among its fields. -/
partial def mkInd (nm : Name) : GT Declaration := do
  let small := nm.toString.startsWith "S"
  let some_ (n d m e : Nat) := if small then chance n d else chance m e
  let nTy := if ← some_ 1 12 1 4 then 2 else 1
  let prop ← some_ 1 3 1 5
  let imp ← if prop then chance 3 4 else chance 1 40
  let nP ← rnd (if small then 2 else 3)
  let poly ← chance 1 3 -- the first parameter is a type
  let pTys : Array Expr := (Array.range nP).map fun i => if i == 0 && poly then .sort l1 else N
  let nmT := fun (t : Nat) => nm.str s!"T{t}"
  let idx ← (Array.range nTy).mapM fun _ => do if small && (← chance 2 3) then return 0 else rnd 3 -- numbers
  let rec params (i : Nat) (xs : Array Expr) (k : Array Expr → GT Expr) : GT Expr := do
    if h : i < pTys.size then withLocalDeclD (.mkSimple s!"p{i}") pTys[i] fun x => do mkForallFVars #[x] (← params (i+1) (xs.push x) k)
    else k xs
  let nat (xs : Array Expr) : G Expr := do
    let o ← xs.filterM fun x => return (← inferType x) == N
    if o.isEmpty then return ← pick #[lit (← rnd 3), .app (c `FZ.fN) (lit 1)]
    let x ← pick o
    pick #[x, lit (← rnd 3), .app (c ``Nat.succ) x, mkApp2 (c ``Nat.add) x (lit 1)]
  let made ← (Array.range nTy).mapM fun t => do
    let ty ← params 0 #[] fun _ => return idx[t]!.fold (fun _ _ b => arr N b) (.sort (if prop then .zero else l1))
    let ctors ← (Array.range (← if small && (← chance 7 8) then pure 1 else rnd 4)).mapM fun j => do
      let cty ← params 0 #[] fun ps => do
        let occ (u : Nat) (xs : Array Expr) : G Expr := do
          return mkAppN (mkAppN (c (nmT u)) ps) (← (Array.range idx[u]!).mapM fun _ => nat xs)
        let rec fields (i : Nat) (xs : Array Expr) : GT Expr := do
          let i+1 := i | occ t xs
          let mut d := N
          let before := (← getEnv).constants.map₂.toArray.filter fun (_, i) => i.isInductive && (i.type.isSort || i.type == arr N (.sort l1))
          if small && !before.isEmpty && (← chance 1 3) then
            let (q, i) ← pick before
            d ← if i.type.isSort then pure (c q) else pure (.app (c q) (← nat xs))
          else match ← rnd (if small then 6 else 11) with
            | 0 | 1 => pure ()
            | 2 => d := if poly && nP > 0 then ps[0]! else c `FZ.B
            | 3 => d := .app (c `FZ.r) (← nat xs)
            | 4 => d := mkApp3 (c ``Eq [l1]) N (← nat xs) (← nat xs)
            | _ =>
              let b : Block := { prop, self := do occ (← rnd nTy) xs, nat := nat xs }
              d ← gen b (← pick #[0, 1, 1, 2, 2]) (.sort (if prop != (← chance 1 16) then .zero else l1))
          withLocalDeclD (.mkSimple s!"f{i}") d fun x => do mkForallFVars #[x] (← fields i (xs.push x))
        fields (← rnd 4) ps
      return { name := (nmT t).str s!"c{j}", type := cty : Constructor }
    let one := ctors.size == 1
    return { name := nmT t, type := ty, ctors := ctors.toList, isImpredicative := imp, hasEta := false,
             isK := one && prop && (← chance 1 8), hasProjections := one && (← chance 1 (if prop || idx[t]! > 0 then 40 else 4)),
             hasLargeElim := ← if prop then chance 1 20 else chance 39 40 : InductiveType }
  return .inductDecl [] nP made.toList false

/-- does a field in the constructor type `t` mention the block `nm`? -/
partial def isRec (nm : Name) : Expr → Bool
  | .forallE _ a b _ => (a.find? fun e => e.isConst && nm.isPrefixOf e.constName!).isSome || isRec nm b
  | _ => false
/-- The block without its recursors. `nested`: Lean's numNested, none when
Lean rejects the block (audit.patch: 2^32 - 1 says nothing). -/
def xInd (nm : Name) (nested : Option Nat) (d : Declaration) : Ex Unit := do
  let .inductDecl _ nP ts _ := d | return
  let all ← ts.mapM fun t => xName t.name
  let ids (l : List Nat) := "[" ++ ", ".intercalate (l.map toString) ++ "]"
  let rc := ts.any fun t => t.ctors.any fun k => isRec nm k.type
  let mut cs := []; let mut tys := []
  for t in ts do
    let ti ← xName t.name
    let ks ← t.ctors.mapM fun k => xName k.name
    for (k, i) in t.ctors.zipIdx do
      cs := cs ++ [s!"\{\"cidx\":{i},\"induct\":{ti},\"isUnsafe\":false,\"levelParams\":[],\"name\":{ks[i]!},\"numFields\":{k.type.getForallArity - nP},\"numParams\":{nP},\"type\":{← xExpr k.type}}"]
    tys := tys ++ [s!"\{\"all\":{ids all},\"ctors\":{ids ks},\"hasEta\":{t.hasEta},\"hasLargeElim\":{t.hasLargeElim},\"hasProjections\":{t.hasProjections},\"isImpredicative\":{t.isImpredicative},\"isK\":{t.isK},\"isRec\":{rc},\"isUnsafe\":false,\"levelParams\":[],\"name\":{ti},\"numIndices\":{t.type.getForallArity - nP},\"numNested\":{nested.getD (2^32 - 1)},\"numParams\":{nP},\"type\":{← xExpr t.type}}"]
  modify fun s => { s with out := s.out.push s!"\{\"inductive\":\{\"ctors\":[{", ".intercalate cs}],\"recs\":[],\"types\":[{", ".intercalate tys}]}}" }

/-- `bad.txt`: name, size, `ok` or Lean's message, the block -/
def runBad (n : Nat) (out : String) : GT Unit := do
  let (pre, st) ← loadPrefix "base.ndjson"
  let env := (← getEnv).toKernelEnv
  let mut st := st; let mut txt := ""; let mut ok := 0; let mut bad := 0
  for i in [0:n] do
    let nm := Name.mkSimple s!"X{i}"
    let d ← mkInd nm
    let .inductDecl _ _ ts _ := d | continue
    let some r := leanSays env d | continue
    let (nested, msg) ← match r with
      | .ok env => ok := ok + 1; pure (match env.find? (nm.str "T0") with | some (.inductInfo i) => some i.numNested | _ => none, "ok")
      | .error e => bad := bad + 1; pure (none, (((← (e.toMessageData {}).toString).splitOn "\n").headD ""))
    let ((), st') := (xInd nm nested d).run st
    st := st'
    let size := ts.foldl (fun n t => t.ctors.foldl (fun n k => n + 1 + k.type.sizeWithoutSharing) n) 0
    let show_ (t : InductiveType) := s!"{t.name} : {t.type}" ++ String.join (t.ctors.map fun k => s!" | {k.name.getString!} : {k.type}")
    txt := txt ++ s!"{nm}\t{size}\t{msg}\t{((" and ".intercalate (ts.map show_)).replace "\n" " ")}\n"
  writeAfter (out ++ ".ndjson") pre st
  IO.FS.writeFile (out ++ ".txt") txt
  IO.println s!"made {ok} valid, {bad} not"

def runGood (n : Nat) (out : String) : GT Unit := do
  let valid (d : Declaration) : MetaM Bool := return (leanSays (← getEnv).toKernelEnv d) matches some (.ok _)
  let mut names : Array Name := #[]
  for i in [0:n] do
    let mut d : Declaration := .quotDecl
    for _ in [0:12] do
      d ← mkInd (.mkSimple s!"{out}_{i}")
      if ← valid d then break
    let .inductDecl lps np ts u := d | continue
    for _ in [0:6] do -- more flags, where Lean takes them
      let ts' ← ts.mapM fun t => do
        let p ← chance 1 2
        return { t with isK := t.isImpredicative && (← chance 1 2), hasProjections := p, hasEta := p && (← chance 2 3), hasLargeElim := ← chance 3 4 }
      if ← valid (.inductDecl lps np ts' u) then d := .inductDecl lps np ts' u; break
    if ← valid d then
      try addDecl d; names := names ++ (ts.map (·.name)).toArray catch _ => pure ()
  writeModule (← getEnv) (out ++ ".olean")
  IO.FS.writeFile (out ++ ".names") (" ".intercalate (names.map toString).toList)
  IO.println s!"made {names.size} types"

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot) ["."]
  enableInitializersExecution
  let [s, n, out] := args | throw (IO.userError "SEED N OUT")
  let env ← importModules #[{ module := `Init }, { module := `FzBase }] {}
  let act : GT Unit := if out == "bad" then runBad n.toNat! out else runGood n.toNat! out
  let run : MetaM Unit := do (act.run (← containers ((← IO.getEnv "LEANFUZZ_ILL") == some "1"))).run' (mkStdGen s.toNat!)
  discard <| run.run'.toIO { fileName := "g", fileMap := default, maxHeartbeats := 0 } { env := env.setMainModule (.mkSimple out) }
