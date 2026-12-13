import leanSphincs

/-!
A check: this file adds no axiom. It fails to build if a headline theorem, or any declaration of any
module of the library (`Model.…`, `Scheme.…`, `Statements.…`, `Proof.…` and `leanSphincs`), depends on
an axiom other than `propext`, `Classical.choice` and `Quot.sound`: for instance the `sorryAx` of
`sorry` or the `Lean.ofReduceBool` of `native_decide`.
-/

/-- info: 'leanSphincs.unforgeabilityStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.unforgeabilityStandardUsers

/-- info: 'leanSphincs.unforgeabilityAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.unforgeabilityAutomatedUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityStandardUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityAutomatedUsers

/-- info: 'leanSphincs.multiUserUnforgeabilityStandardSignMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityStandardSignMode

/-- info: 'leanSphincs.multiUserUnforgeabilityAutomatedSignMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.multiUserUnforgeabilityAutomatedSignMode

/-- info: 'leanSphincs.fixedCostsStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.fixedCostsStandardUsers

/-- info: 'leanSphincs.fixedCostsAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.fixedCostsAutomatedUsers

/-- info: 'leanSphincs.correctness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.correctness

/-- info: 'leanSphincs.signingCostStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.signingCostStandardUsers

/-- info: 'leanSphincs.signingCostAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.signingCostAutomatedUsers

/-- info: 'leanSphincs.randomPermutationModelEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.randomPermutationModelEquiv

/-- info: 'leanSphincs.randomPermutationModelEquiv_prEvent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.randomPermutationModelEquiv_prEvent

/-- info: 'leanSphincs.seedRecoveryStandardUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.seedRecoveryStandardUsers

/-- info: 'leanSphincs.seedRecoveryAutomatedUsers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.seedRecoveryAutomatedUsers

/-- info: 'leanSphincs.qromUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromUnforgeabilityStandard

/-- info: 'leanSphincs.qromUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qromUnforgeabilityAutomated

/-- info: 'leanSphincs.romWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romWin_le

/-- info: 'leanSphincs.romWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romWin_half

/-- info: 'leanSphincs.romChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romChoiceWin_le

/-- info: 'leanSphincs.romChoiceWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romChoiceWin_half

/-- info: 'leanSphincs.qrpmUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmUnforgeabilityStandard

/-- info: 'leanSphincs.qrpmUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.qrpmUnforgeabilityAutomated

/-- info: 'leanSphincs.permutationWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.permutationWin_le

/-- info: 'leanSphincs.permutationWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.permutationWin_half

/-- info: 'leanSphincs.rpmChoiceWin_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmChoiceWin_le

/-- info: 'leanSphincs.rpmChoiceWin_half' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmChoiceWin_half

/-- info: 'leanSphincs.rpmMeasuredUnforgeabilityStandard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmMeasuredUnforgeabilityStandard

/-- info: 'leanSphincs.rpmMeasuredUnforgeabilityAutomated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmMeasuredUnforgeabilityAutomated

/-- info: 'leanSphincs.romWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romWin_standard_le

/-- info: 'leanSphincs.romChoiceWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romChoiceWin_standard_le

/-- info: 'leanSphincs.romWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romWin_automated_le

/-- info: 'leanSphincs.romChoiceWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.romChoiceWin_automated_le

/-- info: 'leanSphincs.permutationWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.permutationWin_standard_le

/-- info: 'leanSphincs.rpmChoiceWin_standard_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmChoiceWin_standard_le

/-- info: 'leanSphincs.permutationWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.permutationWin_automated_le

/-- info: 'leanSphincs.rpmChoiceWin_automated_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms leanSphincs.rpmChoiceWin_automated_le

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : Array (Name × Name) := #[]
  for h : i in [0:env.header.moduleNames.size] do
    let m := env.header.moduleNames[i]
    unless m == `leanSphincs || [`Model, `Scheme, `Statements, `Proof].contains m.getRoot do continue
    for name in env.header.moduleData[i]!.constNames do
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do bad := bad.push (name, axiomName)
  unless bad.isEmpty do
    throwError m!"declarations with axioms outside propext, Classical.choice, Quot.sound: {bad.toList}"
