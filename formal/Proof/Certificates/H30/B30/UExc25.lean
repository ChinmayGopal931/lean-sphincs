module

public import Proof.Certificates.H30.B30.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem excTabs_h30_b30_25_c0 : checkHingeCells 160 30 30 17 10 0 envExc_h30_b30 (excTabs_h30_b30_25.getD 0 ⟨0, []⟩) 0 13 = true := by decide +kernel
theorem excTabs_h30_b30_25_ok : excTabs_h30_b30_25.all (checkHingeTable 160 30 30 17 10 0 envExc_h30_b30) = true :=
  hingeTables_one_of_cells 13 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    excTabs_h30_b30_25_c0

end leanSphincs.Security.Unified
