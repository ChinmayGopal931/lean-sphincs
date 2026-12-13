module

public import Proof.Certificates.H30.B30.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem covCerts_h30_b30_c0 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 0 19 = true := by decide +kernel
theorem covCerts_h30_b30_c1 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 19 19 = true := by decide +kernel
theorem covCerts_h30_b30_c2 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 38 20 = true := by decide +kernel
theorem covCerts_h30_b30_c3 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 58 19 = true := by decide +kernel
theorem covCerts_h30_b30_c4 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 77 20 = true := by decide +kernel
theorem covCerts_h30_b30_c5 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 97 19 = true := by decide +kernel
theorem covCerts_h30_b30_c6 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 116 19 = true := by decide +kernel
theorem covCerts_h30_b30_c7 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 135 20 = true := by decide +kernel
theorem covCerts_h30_b30_c8 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 155 19 = true := by decide +kernel
theorem covCerts_h30_b30_c9 : checkCovCells 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 174 20 = true := by decide +kernel
theorem covCerts_h30_b30_ok : checkCovCerts 160 30 30 17 10 envExc_h30_b30 covCerts_h30_b30 = true :=
  checkCovCerts_of_cells 194 (by decide +kernel) (by decide +kernel)
    (checkCovCells_append (checkCovCells_append (checkCovCells_append (checkCovCells_append (checkCovCells_append (checkCovCells_append (checkCovCells_append (checkCovCells_append (checkCovCells_append covCerts_h30_b30_c0 covCerts_h30_b30_c1) covCerts_h30_b30_c2) covCerts_h30_b30_c3) covCerts_h30_b30_c4) covCerts_h30_b30_c5) covCerts_h30_b30_c6) covCerts_h30_b30_c7) covCerts_h30_b30_c8) covCerts_h30_b30_c9)

end leanSphincs.Security.Unified
