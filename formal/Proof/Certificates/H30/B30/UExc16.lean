module

public import Proof.Certificates.H30.B30.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem excTabs_h30_b30_16_c0 : checkHingeCells 160 30 30 17 10 0 envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 0 17 = true := by decide +kernel
theorem excTabs_h30_b30_16_c1 : checkHingeCells 160 30 30 17 10 0 envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 17 17 = true := by decide +kernel
theorem excTabs_h30_b30_16_c2 : checkHingeCells 160 30 30 17 10 0 envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 34 17 = true := by decide +kernel
theorem excTabs_h30_b30_16_c3 : checkHingeCells 160 30 30 17 10 0 envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 51 17 = true := by decide +kernel
theorem excTabs_h30_b30_16_c4 : checkHingeCells 160 30 30 17 10 0 envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 68 17 = true := by decide +kernel
theorem excTabs_h30_b30_16_ok : excTabs_h30_b30_16.all (checkHingeTable 160 30 30 17 10 0 envExc_h30_b30) = true :=
  hingeTables_one_of_cells 85 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append excTabs_h30_b30_16_c0 excTabs_h30_b30_16_c1) excTabs_h30_b30_16_c2) excTabs_h30_b30_16_c3) excTabs_h30_b30_16_c4)

end leanSphincs.Security.Unified
