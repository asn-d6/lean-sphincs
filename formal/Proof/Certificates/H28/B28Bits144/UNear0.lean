module

public import Proof.Certificates.H28.B28Bits144.UData

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxRecDepth 1000000
set_option maxHeartbeats 0
set_option Elab.async false

theorem nearTabs_h28_b28_bits144_0_ok : nearTabs_h28_b28_bits144_0.all (checkHingeTable 160 28 28 17 10 1 envExc_h28_b28_bits144) = true := by decide +kernel

end leanSphincs.Security.Unified
