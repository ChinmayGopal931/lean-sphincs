module

public import Proof.Certificates.H30.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem intervals_h30_b20_96_ok : intervals_h30_b20_96.all (checkInterval 160 40 30 20 17 10 129725 envExc_h30_b20 envDelta_h30_b20 excTabs_h30_b20 nearTabs_h30_b20 p1Tabs_h30_b20 covCerts_h30_b20 deltaCands_h30_b20) = true := by decide +kernel
theorem intervals_h30_b20_97_ok : intervals_h30_b20_97.all (checkInterval 160 40 30 20 17 10 129725 envExc_h30_b20 envDelta_h30_b20 excTabs_h30_b20 nearTabs_h30_b20 p1Tabs_h30_b20 covCerts_h30_b20 deltaCands_h30_b20) = true := by decide +kernel

end leanSphincs.Security.Unified
