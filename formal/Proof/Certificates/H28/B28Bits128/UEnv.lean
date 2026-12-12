module

public import Proof.Certificates.H28.B28Bits128.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem envExc_h28_b28_bits128_ok : checkPoisEnv 160 28 28 17 10 454300000 envExc_h28_b28_bits128 = true := by decide +kernel
theorem envDelta_h28_b28_bits128_ok : checkPoisEnv 160 28 28 17 10 454300000 envDelta_h28_b28_bits128 = true := by decide +kernel
theorem cover_h28_b28_bits128_ok : checkIntervalsCover 340282366920938463463374607431768211454 1 intervals_h28_b28_bits128 = true := by decide +kernel

end leanSphincs.Security.Unified
