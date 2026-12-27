import LeanExport.Basic

/-!
# Export the entire logical project to independent checkers

Use every safe total record in the listed project headers, including
private declarations and shared auxiliaries. Keep structured names to
distinguish numeric components from text. A separate reader verifies
the exact seed set against both the graph and the exported declarations.
-/
open Lean
set_option autoImplicit false

private def parts : Name → List Json
  | .anonymous => []
  | .str p s => parts p ++ [toJson s]
  | .num p i => parts p ++ [toJson i]

private def escaped (n : Name) : String :=
  (((n.toString.replace "\\" "\\\\").replace "\t" "\\t").replace "\n" "\\n").replace "\r" "\\r"

def main (args : List String) : IO Unit := do
  let [root, modules, manifest] := args | throw (IO.userError "expected import, modules and seeds")
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := root.toName}] {}
  let kernel := env.toKernelEnv
  let requested ← IO.FS.lines modules
  let wanted : NameSet := .ofList (requested.toList.map String.toName)
  let mut covered := 0
  let mut seen : NameSet := {}
  let mut seeds : Array Name := #[]
  for md in env.header.moduleNames, data in env.header.moduleData do
    unless wanted.contains md do continue
    covered := covered + 1
    for ci in data.constants do
      let n := ci.name
      if ci.isAxiom then throw (IO.userError s!"project axiom {n}")
      if ci.isUnsafe || ci.isPartial || seen.contains n then continue
      let some merged := kernel.find? n | throw (IO.userError s!"absent declaration {n}")
      unless merged == ci do throw (IO.userError s!"different content at {n}")
      seen := seen.insert n
      seeds := seeds.push n
  unless covered == requested.size && !seeds.isEmpty do
    throw (IO.userError "incomplete import")
  seeds := seeds.qsort Name.lt
  IO.FS.withFile manifest .write fun out => do
    out.putStrLn "name\tcomponents"
    for n in seeds do
      out.putStrLn s!"{escaped n}\t{(toJson (parts n)).compress}"
  LeanExport.dumpEnv env (some seeds.toList)
