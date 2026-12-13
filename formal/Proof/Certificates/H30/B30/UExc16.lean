module

public import Proof.Certificates.H30.B30.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem excTabs_h30_b30_16_c0 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 0 19 = true := by decide +kernel
theorem excTabs_h30_b30_16_c1 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 19 19 = true := by decide +kernel
theorem excTabs_h30_b30_16_c2 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 38 20 = true := by decide +kernel
theorem excTabs_h30_b30_16_c3 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 58 19 = true := by decide +kernel
theorem excTabs_h30_b30_16_c4 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 77 20 = true := by decide +kernel
theorem excTabs_h30_b30_16_c5 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 97 19 = true := by decide +kernel
theorem excTabs_h30_b30_16_c6 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 116 19 = true := by decide +kernel
theorem excTabs_h30_b30_16_c7 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 135 20 = true := by decide +kernel
theorem excTabs_h30_b30_16_c8 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 155 19 = true := by decide +kernel
theorem excTabs_h30_b30_16_c9 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (excTabs_h30_b30_16.getD 0 ⟨0, []⟩) 174 20 = true := by decide +kernel
theorem excTabs_h30_b30_16_ok : excTabs_h30_b30_16.all (checkHingeTable 160 30 30 17 10 0 false envExc_h30_b30) = true :=
  hingeTables_one_of_cells 194 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append excTabs_h30_b30_16_c0 excTabs_h30_b30_16_c1) excTabs_h30_b30_16_c2) excTabs_h30_b30_16_c3) excTabs_h30_b30_16_c4) excTabs_h30_b30_16_c5) excTabs_h30_b30_16_c6) excTabs_h30_b30_16_c7) excTabs_h30_b30_16_c8) excTabs_h30_b30_16_c9)

end leanSphincs.Security.Unified
