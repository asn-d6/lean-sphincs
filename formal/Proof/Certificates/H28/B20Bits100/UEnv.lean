module

public import Proof.Certificates.H28.B20Bits100.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem envExc_h28_b20_bits100_ok : checkPoisEnv 160 28 20 17 10 18860000 envExc_h28_b20_bits100 = true := by decide +kernel
theorem envDelta_h28_b20_bits100_ok : checkPoisEnv 160 28 20 17 10 18860000 envDelta_h28_b20_bits100 = true := by decide +kernel
theorem cover_h28_b20_bits100_ok : checkIntervalsCover 1267650600228229401496703205374 1 intervals_h28_b20_bits100 = true := by decide +kernel

end leanSphincs.Security.Unified
