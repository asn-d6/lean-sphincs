module

public import Proof.Certificates.H28.B28Bits128.UData
public import Proof.Certificates.H28.B28Bits128.UEnv
public import Proof.Certificates.H28.B28Bits128.UNear0
public import Proof.Certificates.H28.B28Bits128.UP1_0
public import Proof.Certificates.H28.B28Bits128.UExc0
public import Proof.Certificates.H28.B28Bits128.UCands0
public import Proof.Certificates.H28.B28Bits128.UIvs0

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxHeartbeats 0

theorem cert_h28_b28_bits128_ok : checkUnifiedCertAt 160 128 40 28 28 17 10 454300000 cert_h28_b28_bits128 = true :=
  checkUnifiedCertAt_of_parts (by decide) (by decide) (by decide)
    envExc_h28_b28_bits128_ok envDelta_h28_b28_bits128_ok
    excTabs_h28_b28_bits128_0_ok
    nearTabs_h28_b28_bits128_0_ok
    p1Tabs_h28_b28_bits128_0_ok
    deltaCands_h28_b28_bits128_0_ok
    cover_h28_b28_bits128_ok
    intervals_h28_b28_bits128_0_ok

end leanSphincs.Security.Unified
