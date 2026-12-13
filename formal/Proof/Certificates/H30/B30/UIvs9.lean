module

public import Proof.Certificates.H30.B30.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem intervals_h30_b30_72_ok : intervals_h30_b30_72.all (checkInterval 160 40 30 30 17 10 33935679 envExc_h30_b30 envDelta_h30_b30 excTabs_h30_b30 nearTabs_h30_b30 p1Tabs_h30_b30 covCerts_h30_b30 deltaCands_h30_b30) = true := by decide +kernel
theorem intervals_h30_b30_73_ok : intervals_h30_b30_73.all (checkInterval 160 40 30 30 17 10 33935679 envExc_h30_b30 envDelta_h30_b30 excTabs_h30_b30 nearTabs_h30_b30 p1Tabs_h30_b30 covCerts_h30_b30 deltaCands_h30_b30) = true := by decide +kernel
theorem intervals_h30_b30_74_ok : intervals_h30_b30_74.all (checkInterval 160 40 30 30 17 10 33935679 envExc_h30_b30 envDelta_h30_b30 excTabs_h30_b30 nearTabs_h30_b30 p1Tabs_h30_b30 covCerts_h30_b30 deltaCands_h30_b30) = true := by decide +kernel
theorem intervals_h30_b30_75_ok : intervals_h30_b30_75.all (checkInterval 160 40 30 30 17 10 33935679 envExc_h30_b30 envDelta_h30_b30 excTabs_h30_b30 nearTabs_h30_b30 p1Tabs_h30_b30 covCerts_h30_b30 deltaCands_h30_b30) = true := by decide +kernel

end leanSphincs.Security.Unified
