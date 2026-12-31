-- Vectors for nested occurrences in a constructor's field, and what reduction
-- leaves of them.
-- The fields are given to the kernel as they are: the elaborator would reduce
-- the redexes. With Lean 4.38 on PATH (writes into the directory it runs in):
--   lean --run nested_fields.lean
--   for v in $(cat names); do LEAN_PATH=.:$(lean --print-libdir) \
--     leanexport --export-unsafe vectors -- $v | \
--     sed 's/"isUnsafe":true/"isUnsafe":false/g' > $v.ndjson; done
-- The verdict in the name is that of Lean's kernel, asked here. A bad_ type
-- is declared unsafe, which skips the positivity check, to have the
-- recursors made; the export takes the flag back.
import Lean
open Lean Meta

def ty : Expr := .sort (.succ .zero)
def nat : Expr := .const ``Nat []
def arr (a b : Expr) : Expr := .forallE `a a b .default
def list (a : Expr) : Expr := .app (.const ``List [.zero]) a
/-- the variables of `e`, `n` binders further in -/
def up (e : Expr) (n : Nat := 1) : Expr := e.liftLooseBVars 0 n
/-- `Nat.rec Nat (fun _ _ => s) n : Type` -/
def natRec (s n : Expr) : Expr :=
  mkApp4 (.const ``Nat.rec [.succ (.succ .zero)]) (.lam `n nat ty .default) nat (.lam `n nat (.lam `x ty (up s 2) .default) .default) n
/-- `let x := v; b` -/
def drop (v b : Expr) : Expr := .letE `x ty v (up b) false
def ind (n : Name) (np : Nat) (t : Expr) (cs : List (Name × Expr)) (unsf := false) : Declaration :=
  .inductDecl [] np [{
    name := n, type := t, ctors := cs.map fun (c, e) => { name := n ++ c, type := e }
    isImpredicative := false, isK := false, hasProjections := false, hasEta := false, hasLargeElim := true }] unsf
/-- `T | leaf | node : field → T` -/
def tree (n : Name) (field : Expr) (unsf : Bool) : Declaration :=
  let T := Expr.const n []
  ind n 0 ty [(`leaf, T), (`node, arr field T)] unsf

/-- the vector's name, the field -/
def fields : List (String × (Expr → Expr)) :=
  -- Lean reduces the head of the field, not an argument: what a step there
  -- would drop is still an occurrence
  [("dropped_let", fun T => .app (.const `ax []) (drop (list T) nat)),
   ("dropped_beta", fun T => .app (.const `ax []) (.app (.lam `x ty nat .default) (list T))),
   ("dropped_major", fun T => .forallE `n nat (natRec nat (drop (list T) (.bvar 0))) .default),
   -- these are dropped by the reduction of the head
   ("dropped_head", fun T => drop (list T) nat),
   ("dropped_literal_major", fun T => natRec nat (drop (list T) (.lit (.natVal 3))))]

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Init }] {}
  let act : CoreM Unit := do
    let mut names := #[]
    let decide (v : String) (t : Name → Expr) : CoreM String := do
      let ok := (← getEnv).toKernelEnv.addDecl {} (tree `T (t `T) false) matches .ok _
      let n := (if ok then "good_" else "bad_") ++ v
      addDecl (tree (.mkSimple n) (t (.mkSimple n)) !ok)
      return n
    addDecl (.axiomDecl { name := `ax, levelParams := [], type := arr ty ty, isUnsafe := false })
    for (v, field) in fields do
      names := names.push (← decide ("nested_occurrence_" ++ v) fun T => field (.const T []))
    IO.FS.writeFile "names" ("\n".intercalate names.toList ++ "\n")
    writeModule (← getEnv) "vectors.olean"
  discard <| act.toIO { fileName := "", fileMap := default } { env := env.setMainModule `vectors }
