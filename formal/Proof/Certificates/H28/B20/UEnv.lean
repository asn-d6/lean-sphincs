module

public import Proof.Certificates.H28.B20.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem envExc_h28_b20_ok : checkPoisEnv 160 28 20 17 10 68500 envExc_h28_b20 = true := by decide +kernel
theorem envDelta_h28_b20_ok : checkPoisEnv 160 28 20 17 10 68500 envDelta_h28_b20 = true := by decide +kernel
theorem cover_h28_b20_ok : checkIntervalsCover 363953715132987497140197967057139967847782416384 1 intervals_h28_b20 = true := by decide +kernel

end leanSphincs.Security.Unified
