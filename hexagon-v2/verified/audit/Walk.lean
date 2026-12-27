import Lean

/-!
# Dependency graph computed directly from kernel terms

Read the module list supplied by the build. Index every constant record
in those module headers. For each reachable name read the type and the
body, including the bodies of theorems and opaque declarations, directly
from the kernel environment. The two edge columns record term dependencies and
additional links from inductive packages and recursor rules. The last
column preserves numeric and string components for export comparison. No stored axiom lists enter
this computation. The Python auditor computes reachability on this graph.
-/
open Lean
set_option autoImplicit false

private def escapeField (s : String) : String :=
  (((s.replace "\\" "\\\\").replace "\t" "\\t").replace "\n" "\\n").replace "\r" "\\r"

private def parts : Name → List Json
  | .anonymous => []
  | .str p s => parts p ++ [toJson s]
  | .num p i => parts p ++ [toJson i]

private def label : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "thm"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "ind"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

private def extra (ci : ConstantInfo) : NameSet := Id.run do
  let mut more : NameSet := {}
  match ci with
  | .recInfo r =>
    for rule in r.rules do
      more := (more.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet
  | .inductInfo t =>
    for i in t.all do more := (more.insert i).insert (mkRecName i)
    for i in [:t.numNested] do
      more := more.insert ((mkRecName t.all.head!).appendIndexAfter (i+1))
  | .ctorInfo c => more := more.insert c.induct
  | .quotInfo _ => more := .ofList [``Quot, ``Quot.mk, ``Quot.ind, ``Quot.lift]
  | _ => pure ()
  return more

private def numberList (ids : Std.HashMap Name Nat) (set : NameSet) : String :=
  String.intercalate "," (set.toList.map fun d => toString ids[d]!)

def main (args : List String) : IO Unit := do
  let [root, manifest] := args | throw <| IO.userError "expected root module and module list"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := root.toName}] {}
  let kernel := env.toKernelEnv
  let requested ← IO.FS.lines manifest
  let wanted : NameSet := .ofList (requested.toList.map String.toName)
  let out ← IO.getStdout
  let mut records := 0
  let mut modules := 0
  let mut queue : Array Name := #[]
  let mut ids : Std.HashMap Name Nat := {}
  for md in env.header.moduleNames, data in env.header.moduleData do
    let project := wanted.contains md
    let imports := String.intercalate "," (data.imports.toList.map fun i => i.module.toString)
    out.putStrLn s!"M\t{md}\t{project}\t{data.constants.size}\t{imports}"
    unless project do continue
    modules := modules + 1
    unless data.constNames.size == data.constants.size do
      throw <| IO.userError s!"Incomplete module header at {md}"
    for n in data.constNames, ci in data.constants do
      unless ci.name == n do throw <| IO.userError s!"Wrong name at {md} / {n}"
      let some merged := kernel.find? n | throw <| IO.userError s!"Missing project declaration {n}"
      unless merged == ci do throw <| IO.userError s!"Different declaration at {md} / {n}"
      if ci.isAxiom then
        throw <| IO.userError s!"Rejected project record {md} / {n}"
      unless ids.contains n do
        ids := ids.insert n queue.size
        queue := queue.push n
      records := records + 1
      out.putStrLn s!"R\t{md}\t{ids[n]!}"
  unless modules == requested.size && !queue.isEmpty do
    throw <| IO.userError s!"Wrong import closure. Found {modules} of {requested.size} modules"
  let seeds := queue.size
  let mut pos := 0
  while pos < queue.size do
    let n := queue[pos]!
    let some ci := kernel.find? n | throw <| IO.userError s!"Missing dependency {n}"
    let some origin := env.getModuleIdxFor? n | throw <| IO.userError s!"Unknown origin {n}"
    let md := env.header.moduleNames[origin.toNat]!
    if ci.isAxiom && !#[``propext,``Quot.sound,``Classical.choice].contains n then
      throw <| IO.userError s!"Unapproved axiom {n}"
    let deps := ci.getUsedConstantsAsSet
    let more := extra ci
    for d in deps ++ more do
      unless ids.contains d do
        ids := ids.insert d queue.size
        queue := queue.push d
    out.putStrLn s!"C\t{pos}\t{md}\t{label ci}\t{ci.isUnsafe}\t{ci.isPartial}\t{escapeField n.toString}\t{numberList ids deps}\t{numberList ids more}\t{(toJson (parts n)).compress}"
    pos := pos + 1
  out.putStrLn s!"PASS\t{modules}\t{records}\t{seeds}\t{pos}"
