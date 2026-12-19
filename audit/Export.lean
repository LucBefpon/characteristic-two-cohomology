import LeanExport.Basic

/-!
# Export all logical declarations for external checking

The input environment contains the complete project and the standalone
article checks. The theorem names alone do not determine the export.
Every total safe project constant is a root, including private constants.
The standard Lean exporter includes their complete library dependencies.
Run with lean --run as documented in README.md.
-/
open Lean
set_option autoImplicit false

private def localModule (m : Name) : Bool := m.getRoot == `CharTwo || m.getRoot == `Frontier

private def encode (n : Name) : String :=
  (((n.toString.replace "\\" "\\\\").replace "\n" "\\n").replace "\t" "\\t").replace "\r" "\\r"

def main (args : List String) : IO Unit := do
  let [manifest] := args | throw (IO.userError "expected a seed-manifest path")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `CharTwo.Audit.Statements }] {}
  let mut roots := #[]
  for (name, ci) in env.constants do
    let some i := env.getModuleIdxFor? name | continue
    let md := env.header.moduleNames[i.toNat]!
    if localModule md && !ci.isPartial && !ci.isUnsafe then
      if ci.isAxiom then throw (IO.userError s!"project axiom {name}")
      roots := roots.push name
  for n in #[`CharTwo.verifiedStatements,`Article.main_A,`Article.main_B,`Article.at_pair] do
    unless roots.contains n do throw (IO.userError s!"missing declaration {n}")
  roots := roots.qsort Name.lt
  IO.FS.withFile manifest .write fun out => do
    out.putStrLn "module\ttheorem\tname"
    for n in roots do
      let some i := env.getModuleIdxFor? n | throw (IO.userError s!"missing origin of {n}")
      let some ci := env.find? n | throw (IO.userError s!"missing constant {n}")
      out.putStrLn s!"{env.header.moduleNames[i.toNat]!}\t{ci.isTheorem}\t{encode n}"
  LeanExport.dumpEnv env (some roots.toList)
