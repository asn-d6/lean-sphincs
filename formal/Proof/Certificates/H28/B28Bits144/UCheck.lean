module

public import Proof.Certificates.H28.B28Bits144.UData
public import Proof.Certificates.H28.B28Bits144.UEnv
public import Proof.Certificates.H28.B28Bits144.UNear0
public import Proof.Certificates.H28.B28Bits144.UP1_0
public import Proof.Certificates.H28.B28Bits144.UExc0
public import Proof.Certificates.H28.B28Bits144.UCands0
public import Proof.Certificates.H28.B28Bits144.UIvs0

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxHeartbeats 0

theorem cert_h28_b28_bits144_ok : checkUnifiedCertAt 160 144 40 28 28 17 10 88970000 cert_h28_b28_bits144 = true :=
  checkUnifiedCertAt_of_parts (by decide) (by decide) (by decide)
    envExc_h28_b28_bits144_ok envDelta_h28_b28_bits144_ok
    excTabs_h28_b28_bits144_0_ok
    nearTabs_h28_b28_bits144_0_ok
    p1Tabs_h28_b28_bits144_0_ok
    deltaCands_h28_b28_bits144_0_ok
    cover_h28_b28_bits144_ok
    intervals_h28_b28_bits144_0_ok

end leanSphincs.Security.Unified
