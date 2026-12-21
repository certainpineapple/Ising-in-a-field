import IsingInAField
import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies of project theorems. -/

open Lean Elab Command in
run_cmd do
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  let declarations := env.constants.fold
    (fun (names : Array Name) name info =>
      if (`IsingInAField).isPrefixOf name && !name.isInternal then
        match info with
        | .thmInfo _ | .axiomInfo _ => names.push name
        | _ => names
      else names) #[]
  if declarations.isEmpty then
    throwError "No IsingInAField theorems found"
  -- Reuse the traversal state after checking the axioms found for each theorem.
  let mut audited : CollectAxioms.State := {}
  for name in declarations do
    let (_, next) := ((CollectAxioms.collect name).run env).run audited
    for assumption in next.axioms do
      unless allowed.contains assumption do
        throwError m!"{name} depends on an unexpected axiom {assumption}"
    audited := { next with axioms := #[] }
  logInfo m!"Audited {declarations.size} IsingInAField theorems."

-- Fail if the default imports drop any of these E23 results.
open IsingInAField.CornerActualScan Filter

#print axioms criticalTrial_manuscript_definition
#print axioms criticalPeriodic_spec_gap
#print axioms criticalStableCut_manuscript_sign
#print axioms criticalBinarySign_rank
#print axioms criticalStableCyclicCut_binaryRank_le
#print axioms criticalStableCut_schmidtRank_binary
#print axioms criticalStableCyclicCut_schmidtRank_le
#print axioms criticalPeriodicPrefix_renyi_uniform
#print axioms criticalEqualArcTranslated_renyi_limit
#print axioms criticalFolding_allPrefix_bound
#print axioms criticalFolding_manuscript_main

-- Also check the quantifier, strictness and both constants of the main theorem.
example :
    (∀ D : ℕ, 0 < D → 0 < criticalTrialDelta D) ∧
    12 / (1 + 2 * Real.sqrt 6) ≤ liminf criticalTrialPressureExponent atTop ∧
    liminf criticalTrialPressureExponent atTop ≤ limsup criticalTrialPressureExponent atTop ∧
    limsup criticalTrialPressureExponent atTop ≤ 24 :=
  criticalFolding_manuscript_main
