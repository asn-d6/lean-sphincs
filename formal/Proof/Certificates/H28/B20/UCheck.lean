module

public import Proof.Certificates.H28.B20.UData
public import Proof.Certificates.H28.B20.UEnv
public import Proof.Certificates.H28.B20.UNear0
public import Proof.Certificates.H28.B20.UP1_0
public import Proof.Certificates.H28.B20.UExc0
public import Proof.Certificates.H28.B20.UExc1
public import Proof.Certificates.H28.B20.UExc2
public import Proof.Certificates.H28.B20.UExc3
public import Proof.Certificates.H28.B20.UExc4
public import Proof.Certificates.H28.B20.UExc5
public import Proof.Certificates.H28.B20.UExc6
public import Proof.Certificates.H28.B20.UExc7
public import Proof.Certificates.H28.B20.UExc8
public import Proof.Certificates.H28.B20.UExc9
public import Proof.Certificates.H28.B20.UExc10
public import Proof.Certificates.H28.B20.UExc11
public import Proof.Certificates.H28.B20.UExc12
public import Proof.Certificates.H28.B20.UExc13
public import Proof.Certificates.H28.B20.UExc14
public import Proof.Certificates.H28.B20.UExc15
public import Proof.Certificates.H28.B20.UExc16
public import Proof.Certificates.H28.B20.UExc17
public import Proof.Certificates.H28.B20.UExc18
public import Proof.Certificates.H28.B20.UExc19
public import Proof.Certificates.H28.B20.UCands0
public import Proof.Certificates.H28.B20.UIvs0
public import Proof.Certificates.H28.B20.UIvs1
public import Proof.Certificates.H28.B20.UIvs2
public import Proof.Certificates.H28.B20.UIvs3
public import Proof.Certificates.H28.B20.UIvs4
public import Proof.Certificates.H28.B20.UIvs5
public import Proof.Certificates.H28.B20.UIvs6
public import Proof.Certificates.H28.B20.UIvs7

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxHeartbeats 0

theorem cert_h28_b20_ok : checkUnifiedCert 160 40 28 20 17 10 68500 cert_h28_b20 = true :=
  checkUnifiedCert_of_parts (by decide) (by decide) (by decide)
    envExc_h28_b20_ok envDelta_h28_b20_ok
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append excTabs_h28_b20_0_ok excTabs_h28_b20_1_ok) excTabs_h28_b20_2_ok) excTabs_h28_b20_3_ok) excTabs_h28_b20_4_ok) excTabs_h28_b20_5_ok) excTabs_h28_b20_6_ok) excTabs_h28_b20_7_ok) excTabs_h28_b20_8_ok) excTabs_h28_b20_9_ok) excTabs_h28_b20_10_ok) excTabs_h28_b20_11_ok) excTabs_h28_b20_12_ok) excTabs_h28_b20_13_ok) excTabs_h28_b20_14_ok) excTabs_h28_b20_15_ok) excTabs_h28_b20_16_ok) excTabs_h28_b20_17_ok) excTabs_h28_b20_18_ok) excTabs_h28_b20_19_ok)
    nearTabs_h28_b20_0_ok
    p1Tabs_h28_b20_0_ok
    deltaCands_h28_b20_0_ok
    cover_h28_b20_ok
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append intervals_h28_b20_0_ok intervals_h28_b20_1_ok) intervals_h28_b20_2_ok) intervals_h28_b20_3_ok) intervals_h28_b20_4_ok) intervals_h28_b20_5_ok) intervals_h28_b20_6_ok) intervals_h28_b20_7_ok) intervals_h28_b20_8_ok) intervals_h28_b20_9_ok) intervals_h28_b20_10_ok) intervals_h28_b20_11_ok) intervals_h28_b20_12_ok) intervals_h28_b20_13_ok) intervals_h28_b20_14_ok) intervals_h28_b20_15_ok)

end leanSphincs.Security.Unified
