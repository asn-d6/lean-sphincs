module

public import Proof.Certificates.H28.B28Bits144.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem envExc_h28_b28_bits144_ok : checkPoisEnv 160 28 28 17 10 88970000 envExc_h28_b28_bits144 = true := by decide +kernel
theorem envDelta_h28_b28_bits144_ok : checkPoisEnv 160 28 28 17 10 88970000 envDelta_h28_b28_bits144 = true := by decide +kernel
theorem cover_h28_b28_bits144_ok : checkIntervalsCover 22300745198530623141535718272648361505980414 1 intervals_h28_b28_bits144 = true := by decide +kernel

end leanSphincs.Security.Unified
