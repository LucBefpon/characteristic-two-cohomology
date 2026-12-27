import Lean

/-!
# Edges visible from the statements

Follow types, bodies of ordinary definitions, and the constructors of
inductives. Ignore theorem proofs and opaque bodies. Only declarations in
the manuscript project are traversed. This supports short inspectable
paths from a theorem type to the definitions used by each printed clause.
-/
open Lean
set_option autoImplicit false

private def project (n : Name) : Bool :=
  #[`CharTwo,`Frontier,`Extension,`ExtensionA204,`Extension2C,`Cohomology,
    `AstraSprint,`Rev59,`LeviCheck,`PhaseTwo,`Manuscript].contains n.getRoot

private def declared (ci : ConstantInfo) : NameSet :=
  ci.type.getUsedConstantsAsSet ++ match ci with
    | .defnInfo d => d.value.getUsedConstantsAsSet
    | .inductInfo i => NameSet.ofList i.ctors
    | _ => {}

private def encode (n : Name) : String :=
  (((n.toString.replace "\\" "\\\\").replace "\t" "\\t").replace "\n" "\\n").replace "\r" "\\r"

def main (args : List String) : IO Unit := do
  let root :: names := args | throw <| IO.userError "expected module and statement roots"
  initSearchPath (← findSysroot)
  let env ← importModules #[{module := root.toName}] {}
  let out ← IO.getStdout
  let kernel := env.toKernelEnv
  let mut queue := (names.map String.toName).toArray
  let mut known : NameSet := .ofList queue.toList
  let mut i := 0
  while i < queue.size do
    let n := queue[i]!
    let some ci := kernel.find? n | throw <| IO.userError s!"Missing constant {n}"
    let some idx := env.getModuleIdxFor? n | throw <| IO.userError s!"No module for {n}"
    let md := env.header.moduleNames[idx.toNat]!
    unless project md do throw <| IO.userError s!"Unexpected origin for {n} in {md}"
    if i < names.length && !ci.isTheorem then throw <| IO.userError s!"Expected theorem {n}"
    let mut links := #[]
    for d in declared ci do
      let some j := env.getModuleIdxFor? d | throw <| IO.userError s!"No module for {d}"
      unless project env.header.moduleNames[j.toNat]! do continue
      links := links.push (encode d)
      unless known.contains d do
        known := known.insert d
        queue := queue.push d
    out.putStrLn s!"T\t{md}\t{encode n}\t{String.intercalate "\t" links.toList}"
    i := i + 1
  out.putStrLn s!"PASS\t{names.length}\t{queue.size}"
