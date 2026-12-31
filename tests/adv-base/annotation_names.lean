-- Vectors for the type annotations `outParam A`, `semiOutParam A`, `optParam A a`
-- and `autoParam A t`: a field of such a type is an `A` in the recursor. The
-- kernel knows them by name, and a file may define the names itself.
-- With Lean 4.38 on PATH (writes into the directory it runs in):
--   lean --run annotation_names.lean
--   for v in $(cat names); do LEAN_PATH=. leanexport $v -- boom U > $v.ndjson; done
-- Lean's kernel refuses the bad_ types: it checks the type of the recursor it
-- makes. They are declared with `mk : A → U`, which has that recursor, and
-- `annotation A` is put into `mk` afterwards.
import Lean
open Lean

def prop : Expr := .sort .zero
def lam (n : Name) (t b : Expr) : Expr := .lam n t b .default
def pi (n : Name) (t b : Expr) : Expr := .forallE n t b .default
def false_ : Expr := .const `False []

def ind (n : Name) (t : Expr) (cs : List (Name × Expr)) : Declaration :=
  .inductDecl [] 0 [{
    name := n, type := t, ctors := cs.map fun (c, e) => { name := n ++ c, type := e }
    isImpredicative := t == prop, isK := false, hasProjections := false, hasEta := false, hasLargeElim := t != prop }] false
def defn (n : Name) (t v : Expr) : Declaration :=
  .defnDecl { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }

/-- the vector, the annotation, how many arguments it takes, its value at `A` -/
def vectors : List (String × Name × Nat × Expr) :=
  let true_ := Expr.const `True []
  [("outParam", `outParam, 1, true_), ("semiOutParam", `semiOutParam, 1, true_),
   ("optParam", `optParam, 2, true_), ("autoParam", `autoParam, 2, true_),
   -- Lean's own definition
   ("identity", `outParam, 1, .bvar 0)]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let mut names := #[]
  for (v, ann, n, value) in vectors do
    -- `U | mk : annotation False .. → U`, and `boom : False` from `U.mk True.intro`
    let field := mkAppN (.const ann []) (.replicate n false_)
    let U := Expr.const `U []
    let mk := pi `a field U
    let boom := mkApp3 (.const `U.rec [.zero]) (lam `t U false_) (lam `a false_ (.bvar 0)) (.app (.const `U.mk []) (.const `True.intro []))
    let decls (field : Expr) := [
      ind `True prop [(`intro, .const `True [])], ind `False prop [],
      defn ann (n.iterate (pi `a prop) prop) (n.iterate (lam `a prop) value),
      ind `U (.sort (.succ .zero)) [(`mk, pi `a field U)]]
    let add (env : Kernel.Environment) (d : Declaration) := env.addDecl {} d
    let env0 := (← mkEmptyEnvironment)
    let ok := ((decls field).foldlM add env0.toKernelEnv) matches .ok _
    let name := (if ok then "good_" else "bad_") ++ "annotation_" ++ v
    let declare : CoreM Environment := do for d in decls (if ok then field else false_) do { addDecl d }; getEnv
    let (env, _) ← declare.toIO { fileName := "", fileMap := default } { env := env0.setMainModule (.mkSimple name) }
    -- a proof of False if it is bad; else of `U → False`
    let (t, p) := if ok then (pi `t U false_, lam `t U (mkApp3 (.const `U.rec [.zero]) (lam `t U false_) (lam `a false_ (.bvar 0)) (.bvar 0))) else (false_, boom)
    let boom := ConstantInfo.thmInfo { name := `boom, levelParams := [], type := t, value := p, all := [`boom] }
    let data ← mkModuleData env
    let constants := (data.constants.map fun
      | .ctorInfo c => .ctorInfo (if c.name == `U.mk then { c with type := mk } else c)
      | c => c).push boom
    saveModuleDataParts (.mkSimple name) #[(name ++ ".olean", { data with constants, constNames := data.constNames.push `boom })]
    names := names.push name
  IO.FS.writeFile "names" ("\n".intercalate names.toList ++ "\n")
