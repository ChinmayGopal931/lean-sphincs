module

public import Proof.Certificates.H30.B30.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem covCerts_h30_b30_c0 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 0 17 = true := by decide +kernel
theorem covCerts_h30_b30_c1 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 17 17 = true := by decide +kernel
theorem covCerts_h30_b30_c2 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 34 17 = true := by decide +kernel
theorem covCerts_h30_b30_c3 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 51 17 = true := by decide +kernel
theorem covCerts_h30_b30_c4 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 68 17 = true := by decide +kernel
theorem covCerts_h30_b30_ok : checkCovCerts 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 = true :=
  checkCovCerts_of_cells 85 (by decide +kernel) (by decide +kernel)
    (checkCovCells_append (checkCovCells_append (checkCovCells_append (checkCovCells_append covCerts_h30_b30_c0 covCerts_h30_b30_c1) covCerts_h30_b30_c2) covCerts_h30_b30_c3) covCerts_h30_b30_c4)

end leanSphincs.Security.Unified
