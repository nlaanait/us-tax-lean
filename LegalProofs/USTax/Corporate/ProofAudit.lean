import Lean.Util.CollectAxioms
import Lean.Elab.Command
import LegalProofs.USTax.Corporate.Main
import LegalProofs.USTax.Corporate.FormationTests
import LegalProofs.USTax.Corporate.ReorgCourtTests
import LegalProofs.USTax.Corporate.ReorgCourtWave25Tests
import LegalProofs.USTax.Corporate.LifecycleTests
/-! Inspect the theorem declarations in the compiled corporate modules, including
generated declarations. A downstream proof can depend on an axiom introduced by
an imported module even when the proof source contains no unfinished terms. -/
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut checked := 0
  let mut used : NameSet := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[idx.toNat]!
    unless (`LegalProofs.USTax.Corporate).isPrefixOf moduleName do continue
    unless info matches .thmInfo _ do continue
    for axiomName in ← collectAxioms name do
      used := used.insert axiomName
      unless [``propext, ``Classical.choice, ``Quot.sound].contains axiomName do
        throwError "{name} depends on {axiomName}"
    checked := checked + 1
  if checked == 0 then throwError "no corporate theorems loaded"
  logInfo m!"{checked} compiled corporate theorem declarations checked using {used.toList}"
