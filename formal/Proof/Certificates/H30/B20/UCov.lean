module

public import Proof.Certificates.H30.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem covCerts_h30_b20_c0 : checkCovCells 160 30 20 17 10 envExc_h30_b20 covCerts_h30_b20 0 15 = true := by decide +kernel
theorem covCerts_h30_b20_c1 : checkCovCells 160 30 20 17 10 envExc_h30_b20 covCerts_h30_b20 15 15 = true := by decide +kernel
theorem covCerts_h30_b20_c2 : checkCovCells 160 30 20 17 10 envExc_h30_b20 covCerts_h30_b20 30 16 = true := by decide +kernel
theorem covCerts_h30_b20_ok : checkCovCerts 160 30 20 17 10 envExc_h30_b20 covCerts_h30_b20 = true :=
  checkCovCerts_of_cells 46 (by decide +kernel) (by decide +kernel)
    (checkCovCells_append (checkCovCells_append covCerts_h30_b20_c0 covCerts_h30_b20_c1) covCerts_h30_b20_c2)

end leanSphincs.Security.Unified
