module

public import Proof.Certificates.H28.B28Bits144.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem intervals_h28_b28_bits144_0_ok : intervals_h28_b28_bits144_0.all (checkIntervalAt 160 144 40 28 28 17 10 88970000 envExc_h28_b28_bits144 envDelta_h28_b28_bits144 excTabs_h28_b28_bits144 nearTabs_h28_b28_bits144 p1Tabs_h28_b28_bits144 deltaCands_h28_b28_bits144) = true := by decide +kernel

end leanSphincs.Security.Unified
