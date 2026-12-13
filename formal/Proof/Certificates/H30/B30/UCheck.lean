module

public import Proof.Certificates.H30.B30.UData
public import Proof.Certificates.H30.B30.UEnv
public import Proof.Certificates.H30.B30.UNear0
public import Proof.Certificates.H30.B30.UNear1
public import Proof.Certificates.H30.B30.UNear2
public import Proof.Certificates.H30.B30.UNear3
public import Proof.Certificates.H30.B30.UNear4
public import Proof.Certificates.H30.B30.UP1_0
public import Proof.Certificates.H30.B30.UP1_1
public import Proof.Certificates.H30.B30.UExc0
public import Proof.Certificates.H30.B30.UExc1
public import Proof.Certificates.H30.B30.UExc2
public import Proof.Certificates.H30.B30.UExc3
public import Proof.Certificates.H30.B30.UExc4
public import Proof.Certificates.H30.B30.UExc5
public import Proof.Certificates.H30.B30.UExc6
public import Proof.Certificates.H30.B30.UExc7
public import Proof.Certificates.H30.B30.UExc8
public import Proof.Certificates.H30.B30.UExc9
public import Proof.Certificates.H30.B30.UExc10
public import Proof.Certificates.H30.B30.UExc11
public import Proof.Certificates.H30.B30.UExc12
public import Proof.Certificates.H30.B30.UExc13
public import Proof.Certificates.H30.B30.UExc14
public import Proof.Certificates.H30.B30.UExc15
public import Proof.Certificates.H30.B30.UExc16
public import Proof.Certificates.H30.B30.UExc17
public import Proof.Certificates.H30.B30.UExc18
public import Proof.Certificates.H30.B30.UExc19
public import Proof.Certificates.H30.B30.UExc20
public import Proof.Certificates.H30.B30.UExc21
public import Proof.Certificates.H30.B30.UExc22
public import Proof.Certificates.H30.B30.UExc23
public import Proof.Certificates.H30.B30.UExc24
public import Proof.Certificates.H30.B30.UExc25
public import Proof.Certificates.H30.B30.UExc26
public import Proof.Certificates.H30.B30.UExc27
public import Proof.Certificates.H30.B30.UExc28
public import Proof.Certificates.H30.B30.UExc29
public import Proof.Certificates.H30.B30.UExc30
public import Proof.Certificates.H30.B30.UCands0
public import Proof.Certificates.H30.B30.UCands1
public import Proof.Certificates.H30.B30.UIvs0
public import Proof.Certificates.H30.B30.UIvs1
public import Proof.Certificates.H30.B30.UIvs2
public import Proof.Certificates.H30.B30.UIvs3
public import Proof.Certificates.H30.B30.UIvs4
public import Proof.Certificates.H30.B30.UIvs5
public import Proof.Certificates.H30.B30.UIvs6
public import Proof.Certificates.H30.B30.UIvs7
public import Proof.Certificates.H30.B30.UIvs8
public import Proof.Certificates.H30.B30.UIvs9
public import Proof.Certificates.H30.B30.UIvs10
public import Proof.Certificates.H30.B30.UIvs11

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxHeartbeats 0

theorem cert_h30_b30_ok : checkUnifiedCert 160 40 30 30 17 10 32050000 cert_h30_b30 = true :=
  checkUnifiedCert_of_parts (by decide) (by decide) (by decide)
    envExc_h30_b30_ok envDelta_h30_b30_ok
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append excTabs_h30_b30_0_ok excTabs_h30_b30_1_ok) excTabs_h30_b30_2_ok) excTabs_h30_b30_3_ok) excTabs_h30_b30_4_ok) excTabs_h30_b30_5_ok) excTabs_h30_b30_6_ok) excTabs_h30_b30_7_ok) excTabs_h30_b30_8_ok) excTabs_h30_b30_9_ok) excTabs_h30_b30_10_ok) excTabs_h30_b30_11_ok) excTabs_h30_b30_12_ok) excTabs_h30_b30_13_ok) excTabs_h30_b30_14_ok) excTabs_h30_b30_15_ok) excTabs_h30_b30_16_ok) excTabs_h30_b30_17_ok) excTabs_h30_b30_18_ok) excTabs_h30_b30_19_ok) excTabs_h30_b30_20_ok) excTabs_h30_b30_21_ok) excTabs_h30_b30_22_ok) excTabs_h30_b30_23_ok) excTabs_h30_b30_24_ok) excTabs_h30_b30_25_ok) excTabs_h30_b30_26_ok) excTabs_h30_b30_27_ok) excTabs_h30_b30_28_ok) excTabs_h30_b30_29_ok) excTabs_h30_b30_30_ok)
    (list_all_append (list_all_append (list_all_append (list_all_append nearTabs_h30_b30_0_ok nearTabs_h30_b30_1_ok) nearTabs_h30_b30_2_ok) nearTabs_h30_b30_3_ok) nearTabs_h30_b30_4_ok)
    (list_all_append p1Tabs_h30_b30_0_ok p1Tabs_h30_b30_1_ok)
    (list_all_append deltaCands_h30_b30_0_ok deltaCands_h30_b30_1_ok)
    cover_h30_b30_ok
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append intervals_h30_b30_0_ok intervals_h30_b30_1_ok) intervals_h30_b30_2_ok) intervals_h30_b30_3_ok) intervals_h30_b30_4_ok) intervals_h30_b30_5_ok) intervals_h30_b30_6_ok) intervals_h30_b30_7_ok) intervals_h30_b30_8_ok) intervals_h30_b30_9_ok) intervals_h30_b30_10_ok) intervals_h30_b30_11_ok) intervals_h30_b30_12_ok) intervals_h30_b30_13_ok) intervals_h30_b30_14_ok) intervals_h30_b30_15_ok) intervals_h30_b30_16_ok) intervals_h30_b30_17_ok) intervals_h30_b30_18_ok) intervals_h30_b30_19_ok) intervals_h30_b30_20_ok) intervals_h30_b30_21_ok) intervals_h30_b30_22_ok) intervals_h30_b30_23_ok)

end leanSphincs.Security.Unified
