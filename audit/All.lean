import Cohomology
import Lean

/-!
Check all kernel constants contributed by imported project modules, including
private declarations and generated auxiliaries, against the axiom allowlist.
Run this separately from the root so the audit can import the whole root.
-/
open Lean Elab Command
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let acceptable := #[``propext, ``Classical.choice, ``Quot.sound]
  let project (m : Name) := m.getRoot == `CharTwo || m.getRoot == `Frontier ||
    m.getRoot == `Extension || m.getRoot == `ExtensionA204 || m.getRoot == `Extension2C
  let mods := env.header.moduleNames.filter project
  if mods.size != 2013 then throwError "unexpected module count {mods.size}"
  let mut counts : NameMap (Nat × Nat) := {}
  let mut countsAx : NameMap Nat := {}
  let mut total := 0
  let mut theorems := 0
  for (name, ci) in env.constants do
    let some i := env.getModuleIdxFor? name | continue
    let md := env.header.moduleNames[i.toNat]!
    unless project md do continue
    let axs ← collectAxioms name
    for ax in axs do
      unless acceptable.contains ax do
        throwError "disallowed axiom {ax} in {md} / {name}"
      countsAx := countsAx.insert ax ((countsAx.find? ax).getD 0 + 1)
    let (n, t) := (counts.find? md).getD (0, 0)
    let proof := if ci.isTheorem then 1 else 0
    counts := counts.insert md (n+1,t+proof)
    total := total+1
    theorems := theorems+proof
  if theorems == 0 then throwError "empty project audit"
  for (name, (n,t)) in counts.toList do
    logInfo m!"{name}  kernel declarations {n}  theorem constants {t}"
  for (ax, n) in countsAx.toList do
    logInfo m!"{ax} occurs in {n} transitive axiom sets"
  logInfo m!"PASS  checked {total} kernel declarations including {theorems} theorem constants"
