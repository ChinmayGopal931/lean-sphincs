module

public import Proof.Certificates.H30.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem excTabs_h30_b20_12_c0 : checkHingeCells 160 30 20 17 10 0 envExc_h30_b20 (excTabs_h30_b20_12.getD 0 ⟨0, []⟩) 0 12 = true := by decide +kernel
theorem excTabs_h30_b20_12_c1 : checkHingeCells 160 30 20 17 10 0 envExc_h30_b20 (excTabs_h30_b20_12.getD 0 ⟨0, []⟩) 12 13 = true := by decide +kernel
theorem excTabs_h30_b20_12_ok : excTabs_h30_b20_12.all (checkHingeTable 160 30 20 17 10 0 envExc_h30_b20) = true :=
  hingeTables_one_of_cells 25 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (checkHingeCells_append excTabs_h30_b20_12_c0 excTabs_h30_b20_12_c1)

end leanSphincs.Security.Unified
