module

public import Proof.Certificates.H30.B30.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem deltaCands_h30_b30_119_ok : deltaCands_h30_b30_119.all (checkDeltaCand 160 30 30 17 10 envDelta_h30_b30) = true := by decide +kernel

end leanSphincs.Security.Unified
