module

public import Proof.Certificates.H28.B20Bits128.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem intervals_h28_b20_bits128_0_ok : intervals_h28_b20_bits128_0.all (checkIntervalAt 160 128 40 28 20 17 10 2880000 envExc_h28_b20_bits128 envDelta_h28_b20_bits128 excTabs_h28_b20_bits128 nearTabs_h28_b20_bits128 p1Tabs_h28_b20_bits128 deltaCands_h28_b20_bits128) = true := by decide +kernel

end leanSphincs.Security.Unified
