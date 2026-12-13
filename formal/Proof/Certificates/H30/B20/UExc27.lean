module

public import Proof.Certificates.H30.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem excTabs_h30_b20_27_c0 : checkHingeCells 160 30 20 17 10 0 envExc_h30_b20 (excTabs_h30_b20_27.getD 0 ⟨0, []⟩) 0 20 = true := by decide +kernel
theorem excTabs_h30_b20_27_ok : excTabs_h30_b20_27.all (checkHingeTable 160 30 20 17 10 0 envExc_h30_b20) = true :=
  hingeTables_one_of_cells 20 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    excTabs_h30_b20_27_c0

end leanSphincs.Security.Unified
