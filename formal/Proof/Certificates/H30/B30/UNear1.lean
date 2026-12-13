module

public import Proof.Certificates.H30.B30.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem nearTabs_h30_b30_1_c0 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 0 19 = true := by decide +kernel
theorem nearTabs_h30_b30_1_c1 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 19 19 = true := by decide +kernel
theorem nearTabs_h30_b30_1_c2 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 38 20 = true := by decide +kernel
theorem nearTabs_h30_b30_1_c3 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 58 19 = true := by decide +kernel
theorem nearTabs_h30_b30_1_c4 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 77 20 = true := by decide +kernel
theorem nearTabs_h30_b30_1_c5 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 97 19 = true := by decide +kernel
theorem nearTabs_h30_b30_1_c6 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 116 19 = true := by decide +kernel
theorem nearTabs_h30_b30_1_c7 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 135 20 = true := by decide +kernel
theorem nearTabs_h30_b30_1_c8 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 155 19 = true := by decide +kernel
theorem nearTabs_h30_b30_1_c9 : checkHingeCells 160 30 30 17 10 0 false envExc_h30_b30 (nearTabs_h30_b30_1.getD 0 ⟨0, []⟩) 174 20 = true := by decide +kernel
theorem nearTabs_h30_b30_1_ok : nearTabs_h30_b30_1.all (checkHingeTable 160 30 30 17 10 0 false envExc_h30_b30) = true :=
  hingeTables_one_of_cells 194 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append (checkHingeCells_append nearTabs_h30_b30_1_c0 nearTabs_h30_b30_1_c1) nearTabs_h30_b30_1_c2) nearTabs_h30_b30_1_c3) nearTabs_h30_b30_1_c4) nearTabs_h30_b30_1_c5) nearTabs_h30_b30_1_c6) nearTabs_h30_b30_1_c7) nearTabs_h30_b30_1_c8) nearTabs_h30_b30_1_c9)

end leanSphincs.Security.Unified
