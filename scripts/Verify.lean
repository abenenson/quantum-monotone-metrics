import QuantumMonotoneMetrics.Examples
import QuantumMonotoneMetrics.Recovery
import Mathlib.Tactic.Linter.Lint
import Lean.Util.CollectAxioms

/-! # Lint and axiom audit for the complete public library -/

#lint+ docBlame docBlameThm in QuantumMonotoneMetrics

open Lean Elab Command in
run_cmd liftCoreM do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let declarations ← Batteries.Tactic.Lint.getDeclsInPackage `QuantumMonotoneMetrics
  if declarations.isEmpty then throwError "No library declarations found"
  for decl in declarations do
    for axiomName in ← collectAxioms decl do
      unless allowed.contains axiomName do
        throwError "{decl} uses nonstandard axiom {axiomName}"
  logInfo m!"Checked transitive axioms of {declarations.size} library declarations"
