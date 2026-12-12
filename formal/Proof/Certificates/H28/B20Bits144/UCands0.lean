module

public import Proof.Certificates.H28.B20Bits144.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem deltaCands_h28_b20_bits144_0_ok : deltaCands_h28_b20_bits144_0.all (checkDeltaCand 160 28 20 17 10 envDelta_h28_b20_bits144) = true := by decide +kernel

end leanSphincs.Security.Unified
