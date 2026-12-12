module

public import Proof.Certificates.H28.B20Bits128.UData
public import Proof.Certificates.H28.B20Bits128.UEnv
public import Proof.Certificates.H28.B20Bits128.UNear0
public import Proof.Certificates.H28.B20Bits128.UP1_0
public import Proof.Certificates.H28.B20Bits128.UExc0
public import Proof.Certificates.H28.B20Bits128.UCands0
public import Proof.Certificates.H28.B20Bits128.UIvs0

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxHeartbeats 0

theorem cert_h28_b20_bits128_ok : checkUnifiedCertAt 160 128 40 28 20 17 10 3343000 cert_h28_b20_bits128 = true :=
  checkUnifiedCertAt_of_parts (by decide) (by decide) (by decide)
    envExc_h28_b20_bits128_ok envDelta_h28_b20_bits128_ok
    excTabs_h28_b20_bits128_0_ok
    nearTabs_h28_b20_bits128_0_ok
    p1Tabs_h28_b20_bits128_0_ok
    deltaCands_h28_b20_bits128_0_ok
    cover_h28_b20_bits128_ok
    intervals_h28_b20_bits128_0_ok

end leanSphincs.Security.Unified
