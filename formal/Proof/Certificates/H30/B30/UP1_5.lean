module

public import Proof.Certificates.H30.B30.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p1Tabs_h30_b30_5_c0 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_5.getD 0 ⟨0, []⟩) 0 17 = true := by decide +kernel
theorem p1Tabs_h30_b30_5_c1 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_5.getD 0 ⟨0, []⟩) 17 17 = true := by decide +kernel
theorem p1Tabs_h30_b30_5_c2 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_5.getD 0 ⟨0, []⟩) 34 17 = true := by decide +kernel
theorem p1Tabs_h30_b30_5_c3 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_5.getD 0 ⟨0, []⟩) 51 17 = true := by decide +kernel
theorem p1Tabs_h30_b30_5_c4 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_5.getD 0 ⟨0, []⟩) 68 17 = true := by decide +kernel
theorem p1Tabs_h30_b30_5_ok : p1Tabs_h30_b30_5.all (checkProbTable 160 30 30 17 10 0 envExc_h30_b30) = true :=
  probTables_one_of_cells 85 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkProbCells_append (checkProbCells_append (checkProbCells_append (checkProbCells_append p1Tabs_h30_b30_5_c0 p1Tabs_h30_b30_5_c1) p1Tabs_h30_b30_5_c2) p1Tabs_h30_b30_5_c3) p1Tabs_h30_b30_5_c4)

end leanSphincs.Security.Unified
