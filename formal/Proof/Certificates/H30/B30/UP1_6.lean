module

public import Proof.Certificates.H30.B30.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem p1Tabs_h30_b30_6_c0 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_6.getD 0 ⟨0, []⟩) 0 19 = true := by decide +kernel
theorem p1Tabs_h30_b30_6_c1 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_6.getD 0 ⟨0, []⟩) 19 19 = true := by decide +kernel
theorem p1Tabs_h30_b30_6_c2 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_6.getD 0 ⟨0, []⟩) 38 20 = true := by decide +kernel
theorem p1Tabs_h30_b30_6_c3 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_6.getD 0 ⟨0, []⟩) 58 19 = true := by decide +kernel
theorem p1Tabs_h30_b30_6_c4 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_6.getD 0 ⟨0, []⟩) 77 20 = true := by decide +kernel
theorem p1Tabs_h30_b30_6_c5 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_6.getD 0 ⟨0, []⟩) 97 19 = true := by decide +kernel
theorem p1Tabs_h30_b30_6_c6 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_6.getD 0 ⟨0, []⟩) 116 19 = true := by decide +kernel
theorem p1Tabs_h30_b30_6_c7 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_6.getD 0 ⟨0, []⟩) 135 20 = true := by decide +kernel
theorem p1Tabs_h30_b30_6_c8 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_6.getD 0 ⟨0, []⟩) 155 19 = true := by decide +kernel
theorem p1Tabs_h30_b30_6_c9 : checkProbCells 160 30 30 17 10 0 envExc_h30_b30 (p1Tabs_h30_b30_6.getD 0 ⟨0, []⟩) 174 20 = true := by decide +kernel
theorem p1Tabs_h30_b30_6_ok : p1Tabs_h30_b30_6.all (checkProbTable 160 30 30 17 10 0 envExc_h30_b30) = true :=
  probTables_one_of_cells 194 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkProbCells_append (checkProbCells_append (checkProbCells_append (checkProbCells_append (checkProbCells_append (checkProbCells_append (checkProbCells_append (checkProbCells_append (checkProbCells_append p1Tabs_h30_b30_6_c0 p1Tabs_h30_b30_6_c1) p1Tabs_h30_b30_6_c2) p1Tabs_h30_b30_6_c3) p1Tabs_h30_b30_6_c4) p1Tabs_h30_b30_6_c5) p1Tabs_h30_b30_6_c6) p1Tabs_h30_b30_6_c7) p1Tabs_h30_b30_6_c8) p1Tabs_h30_b30_6_c9)

end leanSphincs.Security.Unified
