module

public import Proof.Certificates.H28.B20Bits100.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem intervals_h28_b20_bits100_0_ok : intervals_h28_b20_bits100_0.all (checkIntervalAt 160 100 40 28 20 17 10 18860000 envExc_h28_b20_bits100 envDelta_h28_b20_bits100 excTabs_h28_b20_bits100 nearTabs_h28_b20_bits100 p1Tabs_h28_b20_bits100 deltaCands_h28_b20_bits100) = true := by decide +kernel

end leanSphincs.Security.Unified
