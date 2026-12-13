module

public import Proof.Certificates.H30.B20.UData
public import Proof.Certificates.H30.B20.UEnv
public import Proof.Certificates.H30.B20.UCov
public import Proof.Certificates.H30.B20.UNear0
public import Proof.Certificates.H30.B20.UNear1
public import Proof.Certificates.H30.B20.UNear2
public import Proof.Certificates.H30.B20.UNear3
public import Proof.Certificates.H30.B20.UNear4
public import Proof.Certificates.H30.B20.UNear5
public import Proof.Certificates.H30.B20.UNear6
public import Proof.Certificates.H30.B20.UNear7
public import Proof.Certificates.H30.B20.UP1_0
public import Proof.Certificates.H30.B20.UP1_1
public import Proof.Certificates.H30.B20.UP1_2
public import Proof.Certificates.H30.B20.UP1_3
public import Proof.Certificates.H30.B20.UP1_4
public import Proof.Certificates.H30.B20.UP1_5
public import Proof.Certificates.H30.B20.UP1_6
public import Proof.Certificates.H30.B20.UP1_7
public import Proof.Certificates.H30.B20.UExc0
public import Proof.Certificates.H30.B20.UExc1
public import Proof.Certificates.H30.B20.UExc2
public import Proof.Certificates.H30.B20.UExc3
public import Proof.Certificates.H30.B20.UExc4
public import Proof.Certificates.H30.B20.UExc5
public import Proof.Certificates.H30.B20.UExc6
public import Proof.Certificates.H30.B20.UExc7
public import Proof.Certificates.H30.B20.UExc8
public import Proof.Certificates.H30.B20.UExc9
public import Proof.Certificates.H30.B20.UExc10
public import Proof.Certificates.H30.B20.UExc11
public import Proof.Certificates.H30.B20.UExc12
public import Proof.Certificates.H30.B20.UExc13
public import Proof.Certificates.H30.B20.UExc14
public import Proof.Certificates.H30.B20.UExc15
public import Proof.Certificates.H30.B20.UCands0
public import Proof.Certificates.H30.B20.UCands1
public import Proof.Certificates.H30.B20.UCands2
public import Proof.Certificates.H30.B20.UCands3
public import Proof.Certificates.H30.B20.UIvs0
public import Proof.Certificates.H30.B20.UIvs1
public import Proof.Certificates.H30.B20.UIvs2
public import Proof.Certificates.H30.B20.UIvs3
public import Proof.Certificates.H30.B20.UIvs4
public import Proof.Certificates.H30.B20.UIvs5
public import Proof.Certificates.H30.B20.UIvs6
public import Proof.Certificates.H30.B20.UIvs7
public import Proof.Certificates.H30.B20.UIvs8
public import Proof.Certificates.H30.B20.UIvs9
public import Proof.Certificates.H30.B20.UIvs10
public import Proof.Certificates.H30.B20.UIvs11
public import Proof.Certificates.H30.B20.UIvs12

@[expose] public section

namespace leanSphincs.Security.Unified

set_option maxHeartbeats 0

theorem cert_h30_b20_ok : checkUnifiedCert 160 40 30 20 17 10 129725 cert_h30_b20 = true :=
  checkUnifiedCert_of_parts (by decide) (by decide) (by decide)
    envExc_h30_b20_ok envDelta_h30_b20_ok
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append excTabs_h30_b20_0_ok excTabs_h30_b20_1_ok) excTabs_h30_b20_2_ok) excTabs_h30_b20_3_ok) excTabs_h30_b20_4_ok) excTabs_h30_b20_5_ok) excTabs_h30_b20_6_ok) excTabs_h30_b20_7_ok) excTabs_h30_b20_8_ok) excTabs_h30_b20_9_ok) excTabs_h30_b20_10_ok) excTabs_h30_b20_11_ok) excTabs_h30_b20_12_ok) excTabs_h30_b20_13_ok) excTabs_h30_b20_14_ok) excTabs_h30_b20_15_ok)
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append nearTabs_h30_b20_0_ok nearTabs_h30_b20_1_ok) nearTabs_h30_b20_2_ok) nearTabs_h30_b20_3_ok) nearTabs_h30_b20_4_ok) nearTabs_h30_b20_5_ok) nearTabs_h30_b20_6_ok) nearTabs_h30_b20_7_ok)
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append p1Tabs_h30_b20_0_ok p1Tabs_h30_b20_1_ok) p1Tabs_h30_b20_2_ok) p1Tabs_h30_b20_3_ok) p1Tabs_h30_b20_4_ok) p1Tabs_h30_b20_5_ok) p1Tabs_h30_b20_6_ok) p1Tabs_h30_b20_7_ok)
    covCerts_h30_b20_ok
    (list_all_append (list_all_append (list_all_append deltaCands_h30_b20_0_ok deltaCands_h30_b20_1_ok) deltaCands_h30_b20_2_ok) deltaCands_h30_b20_3_ok)
    cover_h30_b20_ok
    (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append intervals_h30_b20_0_ok (list_all_append intervals_h30_b20_1_ok intervals_h30_b20_2_ok)) (list_all_append intervals_h30_b20_3_ok (list_all_append intervals_h30_b20_4_ok intervals_h30_b20_5_ok))) (list_all_append (list_all_append intervals_h30_b20_6_ok (list_all_append intervals_h30_b20_7_ok intervals_h30_b20_8_ok)) (list_all_append intervals_h30_b20_9_ok (list_all_append intervals_h30_b20_10_ok intervals_h30_b20_11_ok)))) (list_all_append (list_all_append (list_all_append intervals_h30_b20_12_ok (list_all_append intervals_h30_b20_13_ok intervals_h30_b20_14_ok)) (list_all_append intervals_h30_b20_15_ok (list_all_append intervals_h30_b20_16_ok intervals_h30_b20_17_ok))) (list_all_append (list_all_append intervals_h30_b20_18_ok (list_all_append intervals_h30_b20_19_ok intervals_h30_b20_20_ok)) (list_all_append intervals_h30_b20_21_ok (list_all_append intervals_h30_b20_22_ok intervals_h30_b20_23_ok))))) (list_all_append (list_all_append (list_all_append (list_all_append intervals_h30_b20_24_ok (list_all_append intervals_h30_b20_25_ok intervals_h30_b20_26_ok)) (list_all_append intervals_h30_b20_27_ok (list_all_append intervals_h30_b20_28_ok intervals_h30_b20_29_ok))) (list_all_append (list_all_append intervals_h30_b20_30_ok (list_all_append intervals_h30_b20_31_ok intervals_h30_b20_32_ok)) (list_all_append intervals_h30_b20_33_ok (list_all_append intervals_h30_b20_34_ok intervals_h30_b20_35_ok)))) (list_all_append (list_all_append (list_all_append intervals_h30_b20_36_ok (list_all_append intervals_h30_b20_37_ok intervals_h30_b20_38_ok)) (list_all_append intervals_h30_b20_39_ok (list_all_append intervals_h30_b20_40_ok intervals_h30_b20_41_ok))) (list_all_append (list_all_append intervals_h30_b20_42_ok (list_all_append intervals_h30_b20_43_ok intervals_h30_b20_44_ok)) (list_all_append (list_all_append intervals_h30_b20_45_ok intervals_h30_b20_46_ok) (list_all_append intervals_h30_b20_47_ok intervals_h30_b20_48_ok)))))) (list_all_append (list_all_append (list_all_append (list_all_append (list_all_append intervals_h30_b20_49_ok (list_all_append intervals_h30_b20_50_ok intervals_h30_b20_51_ok)) (list_all_append intervals_h30_b20_52_ok (list_all_append intervals_h30_b20_53_ok intervals_h30_b20_54_ok))) (list_all_append (list_all_append intervals_h30_b20_55_ok (list_all_append intervals_h30_b20_56_ok intervals_h30_b20_57_ok)) (list_all_append intervals_h30_b20_58_ok (list_all_append intervals_h30_b20_59_ok intervals_h30_b20_60_ok)))) (list_all_append (list_all_append (list_all_append intervals_h30_b20_61_ok (list_all_append intervals_h30_b20_62_ok intervals_h30_b20_63_ok)) (list_all_append intervals_h30_b20_64_ok (list_all_append intervals_h30_b20_65_ok intervals_h30_b20_66_ok))) (list_all_append (list_all_append intervals_h30_b20_67_ok (list_all_append intervals_h30_b20_68_ok intervals_h30_b20_69_ok)) (list_all_append intervals_h30_b20_70_ok (list_all_append intervals_h30_b20_71_ok intervals_h30_b20_72_ok))))) (list_all_append (list_all_append (list_all_append (list_all_append intervals_h30_b20_73_ok (list_all_append intervals_h30_b20_74_ok intervals_h30_b20_75_ok)) (list_all_append intervals_h30_b20_76_ok (list_all_append intervals_h30_b20_77_ok intervals_h30_b20_78_ok))) (list_all_append (list_all_append intervals_h30_b20_79_ok (list_all_append intervals_h30_b20_80_ok intervals_h30_b20_81_ok)) (list_all_append intervals_h30_b20_82_ok (list_all_append intervals_h30_b20_83_ok intervals_h30_b20_84_ok)))) (list_all_append (list_all_append (list_all_append intervals_h30_b20_85_ok (list_all_append intervals_h30_b20_86_ok intervals_h30_b20_87_ok)) (list_all_append intervals_h30_b20_88_ok (list_all_append intervals_h30_b20_89_ok intervals_h30_b20_90_ok))) (list_all_append (list_all_append intervals_h30_b20_91_ok (list_all_append intervals_h30_b20_92_ok intervals_h30_b20_93_ok)) (list_all_append (list_all_append intervals_h30_b20_94_ok intervals_h30_b20_95_ok) (list_all_append intervals_h30_b20_96_ok intervals_h30_b20_97_ok)))))))

end leanSphincs.Security.Unified
