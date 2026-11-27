import Borcea.EndpointTenthUpperMass1
import Borcea.EndpointTenthUpperMass2
import Borcea.EndpointTenthUpperMass3
import Borcea.EndpointTenthUpperMass4
import Borcea.EndpointTenthUpperMass5

namespace Borcea.TenthCells

set_option maxRecDepth 10000
set_option maxHeartbeats 0

/- Each leaf is checked separately so the kernel can release its quadrature intermediates. -/
private def cell0_11 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),249⟩
private theorem cell0_11Checked : cell0_11.check ⟨21,(21118/1000),75/1000,(010390625/100000000)⟩ = true := by decide +kernel

private def cell0_12 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),246⟩
private theorem cell0_12Checked : cell0_12.check ⟨21,(21118/1000),(010390625/100000000),(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_10 : Tree := .i (010390625/100000000) cell0_11 cell0_12
private theorem cell0_10Checked : cell0_10.check ⟨21,(21118/1000),75/1000,(01328125/10000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_11Checked, cell0_12Checked⟩

private def cell0_14 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),249⟩
private theorem cell0_14Checked : cell0_14.check ⟨(21118/1000),(21236/1000),75/1000,(010390625/100000000)⟩ = true := by decide +kernel

private def cell0_15 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),247⟩
private theorem cell0_15Checked : cell0_15.check ⟨(21118/1000),(21236/1000),(010390625/100000000),(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_13 : Tree := .i (010390625/100000000) cell0_14 cell0_15
private theorem cell0_13Checked : cell0_13.check ⟨(21118/1000),(21236/1000),75/1000,(01328125/10000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_14Checked, cell0_15Checked⟩

private def cell0_9 : Tree := .x (21118/1000) cell0_10 cell0_13
private theorem cell0_9Checked : cell0_9.check ⟨21,(21236/1000),75/1000,(01328125/10000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_10Checked, cell0_13Checked⟩

private def cell0_16 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),233⟩
private theorem cell0_16Checked : cell0_16.check ⟨21,(21236/1000),(01328125/10000000),(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_8 : Tree := .i (01328125/10000000) cell0_9 cell0_16
private theorem cell0_8Checked : cell0_8.check ⟨21,(21236/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_9Checked, cell0_16Checked⟩

private def cell0_17 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),162⟩
private theorem cell0_17Checked : cell0_17.check ⟨21,(21236/1000),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_7 : Tree := .i (0190625/1000000) cell0_8 cell0_17
private theorem cell0_7Checked : cell0_7.check ⟨21,(21236/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_8Checked, cell0_17Checked⟩

private def cell0_18 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),138⟩
private theorem cell0_18Checked : cell0_18.check ⟨21,(21236/1000),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell0_6 : Tree := .i (030625/100000) cell0_7 cell0_18
private theorem cell0_6Checked : cell0_6.check ⟨21,(21236/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_7Checked, cell0_18Checked⟩

private def cell0_19 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),126⟩
private theorem cell0_19Checked : cell0_19.check ⟨21,(21236/1000),(05375/10000),1⟩ = true := by decide +kernel

private def cell0_5 : Tree := .i (05375/10000) cell0_6 cell0_19
private theorem cell0_5Checked : cell0_5.check ⟨21,(21236/1000),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_6Checked, cell0_19Checked⟩

private def cell0_26 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),250⟩
private theorem cell0_26Checked : cell0_26.check ⟨(21236/1000),(21355/1000),75/1000,(010390625/100000000)⟩ = true := by decide +kernel

private def cell0_27 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),247⟩
private theorem cell0_27Checked : cell0_27.check ⟨(21236/1000),(21355/1000),(010390625/100000000),(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_25 : Tree := .i (010390625/100000000) cell0_26 cell0_27
private theorem cell0_25Checked : cell0_25.check ⟨(21236/1000),(21355/1000),75/1000,(01328125/10000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_26Checked, cell0_27Checked⟩

private def cell0_29 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),250⟩
private theorem cell0_29Checked : cell0_29.check ⟨(21355/1000),(21474/1000),75/1000,(010390625/100000000)⟩ = true := by decide +kernel

private def cell0_30 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),248⟩
private theorem cell0_30Checked : cell0_30.check ⟨(21355/1000),(21474/1000),(010390625/100000000),(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_28 : Tree := .i (010390625/100000000) cell0_29 cell0_30
private theorem cell0_28Checked : cell0_28.check ⟨(21355/1000),(21474/1000),75/1000,(01328125/10000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_29Checked, cell0_30Checked⟩

private def cell0_24 : Tree := .x (21355/1000) cell0_25 cell0_28
private theorem cell0_24Checked : cell0_24.check ⟨(21236/1000),(21474/1000),75/1000,(01328125/10000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_25Checked, cell0_28Checked⟩

private def cell0_31 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),235⟩
private theorem cell0_31Checked : cell0_31.check ⟨(21236/1000),(21474/1000),(01328125/10000000),(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_23 : Tree := .i (01328125/10000000) cell0_24 cell0_31
private theorem cell0_23Checked : cell0_23.check ⟨(21236/1000),(21474/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_24Checked, cell0_31Checked⟩

private def cell0_32 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),165⟩
private theorem cell0_32Checked : cell0_32.check ⟨(21236/1000),(21474/1000),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_22 : Tree := .i (0190625/1000000) cell0_23 cell0_32
private theorem cell0_22Checked : cell0_22.check ⟨(21236/1000),(21474/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_23Checked, cell0_32Checked⟩

private def cell0_33 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),140⟩
private theorem cell0_33Checked : cell0_33.check ⟨(21236/1000),(21474/1000),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell0_21 : Tree := .i (030625/100000) cell0_22 cell0_33
private theorem cell0_21Checked : cell0_21.check ⟨(21236/1000),(21474/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_22Checked, cell0_33Checked⟩

private def cell0_34 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),127⟩
private theorem cell0_34Checked : cell0_34.check ⟨(21236/1000),(21474/1000),(05375/10000),1⟩ = true := by decide +kernel

private def cell0_20 : Tree := .i (05375/10000) cell0_21 cell0_34
private theorem cell0_20Checked : cell0_20.check ⟨(21236/1000),(21474/1000),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_21Checked, cell0_34Checked⟩

private def cell0_4 : Tree := .x (21236/1000) cell0_5 cell0_20
private theorem cell0_4Checked : cell0_4.check ⟨21,(21474/1000),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_5Checked, cell0_20Checked⟩

private def cell0_41 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),248⟩
private theorem cell0_41Checked : cell0_41.check ⟨(21474/1000),(21594/1000),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_42 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),249⟩
private theorem cell0_42Checked : cell0_42.check ⟨(21594/1000),(21715/1000),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_40 : Tree := .x (21594/1000) cell0_41 cell0_42
private theorem cell0_40Checked : cell0_40.check ⟨(21474/1000),(21715/1000),75/1000,(01328125/10000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_41Checked, cell0_42Checked⟩

private def cell0_43 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),239⟩
private theorem cell0_43Checked : cell0_43.check ⟨(21474/1000),(21715/1000),(01328125/10000000),(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_39 : Tree := .i (01328125/10000000) cell0_40 cell0_43
private theorem cell0_39Checked : cell0_39.check ⟨(21474/1000),(21715/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_40Checked, cell0_43Checked⟩

private def cell0_46 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),249⟩
private theorem cell0_46Checked : cell0_46.check ⟨(21715/1000),(21836/1000),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_47 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),249⟩
private theorem cell0_47Checked : cell0_47.check ⟨(21836/1000),(21958/1000),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_45 : Tree := .x (21836/1000) cell0_46 cell0_47
private theorem cell0_45Checked : cell0_45.check ⟨(21715/1000),(21958/1000),75/1000,(01328125/10000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_46Checked, cell0_47Checked⟩

private def cell0_48 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),241⟩
private theorem cell0_48Checked : cell0_48.check ⟨(21715/1000),(21958/1000),(01328125/10000000),(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_44 : Tree := .i (01328125/10000000) cell0_45 cell0_48
private theorem cell0_44Checked : cell0_44.check ⟨(21715/1000),(21958/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_45Checked, cell0_48Checked⟩

private def cell0_38 : Tree := .x (21715/1000) cell0_39 cell0_44
private theorem cell0_38Checked : cell0_38.check ⟨(21474/1000),(21958/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_39Checked, cell0_44Checked⟩

private def cell0_49 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),169⟩
private theorem cell0_49Checked : cell0_49.check ⟨(21474/1000),(21958/1000),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_37 : Tree := .i (0190625/1000000) cell0_38 cell0_49
private theorem cell0_37Checked : cell0_37.check ⟨(21474/1000),(21958/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_38Checked, cell0_49Checked⟩

private def cell0_50 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),142⟩
private theorem cell0_50Checked : cell0_50.check ⟨(21474/1000),(21958/1000),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell0_36 : Tree := .i (030625/100000) cell0_37 cell0_50
private theorem cell0_36Checked : cell0_36.check ⟨(21474/1000),(21958/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_37Checked, cell0_50Checked⟩

private def cell0_51 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),128⟩
private theorem cell0_51Checked : cell0_51.check ⟨(21474/1000),(21958/1000),(05375/10000),1⟩ = true := by decide +kernel

private def cell0_35 : Tree := .i (05375/10000) cell0_36 cell0_51
private theorem cell0_35Checked : cell0_35.check ⟨(21474/1000),(21958/1000),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_36Checked, cell0_51Checked⟩

private def cell0_3 : Tree := .x (21474/1000) cell0_4 cell0_35
private theorem cell0_3Checked : cell0_3.check ⟨21,(21958/1000),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_4Checked, cell0_35Checked⟩

private def cell0_59 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),250⟩
private theorem cell0_59Checked : cell0_59.check ⟨(21958/1000),(22081/1000),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_60 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),250⟩
private theorem cell0_60Checked : cell0_60.check ⟨(22081/1000),(22204/1000),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_58 : Tree := .x (22081/1000) cell0_59 cell0_60
private theorem cell0_58Checked : cell0_58.check ⟨(21958/1000),(22204/1000),75/1000,(01328125/10000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_59Checked, cell0_60Checked⟩

private def cell0_61 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),242⟩
private theorem cell0_61Checked : cell0_61.check ⟨(21958/1000),(22204/1000),(01328125/10000000),(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_57 : Tree := .i (01328125/10000000) cell0_58 cell0_61
private theorem cell0_57Checked : cell0_57.check ⟨(21958/1000),(22204/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_58Checked, cell0_61Checked⟩

private def cell0_64 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),250⟩
private theorem cell0_64Checked : cell0_64.check ⟨(22204/1000),(22328/1000),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_65 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),251⟩
private theorem cell0_65Checked : cell0_65.check ⟨(22328/1000),(22453/1000),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_63 : Tree := .x (22328/1000) cell0_64 cell0_65
private theorem cell0_63Checked : cell0_63.check ⟨(22204/1000),(22453/1000),75/1000,(01328125/10000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_64Checked, cell0_65Checked⟩

private def cell0_66 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),244⟩
private theorem cell0_66Checked : cell0_66.check ⟨(22204/1000),(22453/1000),(01328125/10000000),(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_62 : Tree := .i (01328125/10000000) cell0_63 cell0_66
private theorem cell0_62Checked : cell0_62.check ⟨(22204/1000),(22453/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_63Checked, cell0_66Checked⟩

private def cell0_56 : Tree := .x (22204/1000) cell0_57 cell0_62
private theorem cell0_56Checked : cell0_56.check ⟨(21958/1000),(22453/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_57Checked, cell0_62Checked⟩

private def cell0_67 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),176⟩
private theorem cell0_67Checked : cell0_67.check ⟨(21958/1000),(22453/1000),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_55 : Tree := .i (0190625/1000000) cell0_56 cell0_67
private theorem cell0_55Checked : cell0_55.check ⟨(21958/1000),(22453/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_56Checked, cell0_67Checked⟩

private def cell0_68 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),145⟩
private theorem cell0_68Checked : cell0_68.check ⟨(21958/1000),(22453/1000),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell0_54 : Tree := .i (030625/100000) cell0_55 cell0_68
private theorem cell0_54Checked : cell0_54.check ⟨(21958/1000),(22453/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_55Checked, cell0_68Checked⟩

private def cell0_69 : Tree := .leaf ⟨(0015/1000),(0492/1000),(0494/1000),(0485/1000),130⟩
private theorem cell0_69Checked : cell0_69.check ⟨(21958/1000),(22453/1000),(05375/10000),1⟩ = true := by decide +kernel

private def cell0_53 : Tree := .i (05375/10000) cell0_54 cell0_69
private theorem cell0_53Checked : cell0_53.check ⟨(21958/1000),(22453/1000),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_54Checked, cell0_69Checked⟩

private def cell0_76 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),251⟩
private theorem cell0_76Checked : cell0_76.check ⟨(22453/1000),(22579/1000),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_77 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),251⟩
private theorem cell0_77Checked : cell0_77.check ⟨(22579/1000),(22705/1000),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_75 : Tree := .x (22579/1000) cell0_76 cell0_77
private theorem cell0_75Checked : cell0_75.check ⟨(22453/1000),(22705/1000),75/1000,(01328125/10000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_76Checked, cell0_77Checked⟩

private def cell0_78 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),245⟩
private theorem cell0_78Checked : cell0_78.check ⟨(22453/1000),(22705/1000),(01328125/10000000),(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_74 : Tree := .i (01328125/10000000) cell0_75 cell0_78
private theorem cell0_74Checked : cell0_74.check ⟨(22453/1000),(22705/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_75Checked, cell0_78Checked⟩

private def cell0_80 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),251⟩
private theorem cell0_80Checked : cell0_80.check ⟨(22705/1000),(22959/1000),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_81 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),246⟩
private theorem cell0_81Checked : cell0_81.check ⟨(22705/1000),(22959/1000),(01328125/10000000),(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_79 : Tree := .i (01328125/10000000) cell0_80 cell0_81
private theorem cell0_79Checked : cell0_79.check ⟨(22705/1000),(22959/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_80Checked, cell0_81Checked⟩

private def cell0_73 : Tree := .x (22705/1000) cell0_74 cell0_79
private theorem cell0_73Checked : cell0_73.check ⟨(22453/1000),(22959/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_74Checked, cell0_79Checked⟩

private def cell0_82 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),185⟩
private theorem cell0_82Checked : cell0_82.check ⟨(22453/1000),(22959/1000),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_72 : Tree := .i (0190625/1000000) cell0_73 cell0_82
private theorem cell0_72Checked : cell0_72.check ⟨(22453/1000),(22959/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_73Checked, cell0_82Checked⟩

private def cell0_83 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),149⟩
private theorem cell0_83Checked : cell0_83.check ⟨(22453/1000),(22959/1000),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell0_71 : Tree := .i (030625/100000) cell0_72 cell0_83
private theorem cell0_71Checked : cell0_71.check ⟨(22453/1000),(22959/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_72Checked, cell0_83Checked⟩

private def cell0_84 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),133⟩
private theorem cell0_84Checked : cell0_84.check ⟨(22453/1000),(22959/1000),(05375/10000),1⟩ = true := by decide +kernel

private def cell0_70 : Tree := .i (05375/10000) cell0_71 cell0_84
private theorem cell0_70Checked : cell0_70.check ⟨(22453/1000),(22959/1000),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_71Checked, cell0_84Checked⟩

private def cell0_52 : Tree := .x (22453/1000) cell0_53 cell0_70
private theorem cell0_52Checked : cell0_52.check ⟨(21958/1000),(22959/1000),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_53Checked, cell0_70Checked⟩

private def cell0_2 : Tree := .x (21958/1000) cell0_3 cell0_52
private theorem cell0_2Checked : cell0_2.check ⟨21,(22959/1000),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_3Checked, cell0_52Checked⟩

private def cell0_92 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),251⟩
private theorem cell0_92Checked : cell0_92.check ⟨(22959/1000),(23217/1000),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_93 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),247⟩
private theorem cell0_93Checked : cell0_93.check ⟨(22959/1000),(23217/1000),(01328125/10000000),(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_91 : Tree := .i (01328125/10000000) cell0_92 cell0_93
private theorem cell0_91Checked : cell0_91.check ⟨(22959/1000),(23217/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_92Checked, cell0_93Checked⟩

private def cell0_95 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),252⟩
private theorem cell0_95Checked : cell0_95.check ⟨(23217/1000),(23477/1000),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_96 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),249⟩
private theorem cell0_96Checked : cell0_96.check ⟨(23217/1000),(23477/1000),(01328125/10000000),(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_94 : Tree := .i (01328125/10000000) cell0_95 cell0_96
private theorem cell0_94Checked : cell0_94.check ⟨(23217/1000),(23477/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_95Checked, cell0_96Checked⟩

private def cell0_90 : Tree := .x (23217/1000) cell0_91 cell0_94
private theorem cell0_90Checked : cell0_90.check ⟨(22959/1000),(23477/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_91Checked, cell0_94Checked⟩

private def cell0_97 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),196⟩
private theorem cell0_97Checked : cell0_97.check ⟨(22959/1000),(23477/1000),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_89 : Tree := .i (0190625/1000000) cell0_90 cell0_97
private theorem cell0_89Checked : cell0_89.check ⟨(22959/1000),(23477/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_90Checked, cell0_97Checked⟩

private def cell0_101 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),252⟩
private theorem cell0_101Checked : cell0_101.check ⟨(23477/1000),(2374/100),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_102 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),249⟩
private theorem cell0_102Checked : cell0_102.check ⟨(23477/1000),(2374/100),(01328125/10000000),(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_100 : Tree := .i (01328125/10000000) cell0_101 cell0_102
private theorem cell0_100Checked : cell0_100.check ⟨(23477/1000),(2374/100),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_101Checked, cell0_102Checked⟩

private def cell0_104 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),252⟩
private theorem cell0_104Checked : cell0_104.check ⟨(2374/100),(24006/1000),75/1000,(01328125/10000000)⟩ = true := by decide +kernel

private def cell0_105 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),250⟩
private theorem cell0_105Checked : cell0_105.check ⟨(2374/100),(24006/1000),(01328125/10000000),(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_103 : Tree := .i (01328125/10000000) cell0_104 cell0_105
private theorem cell0_103Checked : cell0_103.check ⟨(2374/100),(24006/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_104Checked, cell0_105Checked⟩

private def cell0_99 : Tree := .x (2374/100) cell0_100 cell0_103
private theorem cell0_99Checked : cell0_99.check ⟨(23477/1000),(24006/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_100Checked, cell0_103Checked⟩

private def cell0_106 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),210⟩
private theorem cell0_106Checked : cell0_106.check ⟨(23477/1000),(24006/1000),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_98 : Tree := .i (0190625/1000000) cell0_99 cell0_106
private theorem cell0_98Checked : cell0_98.check ⟨(23477/1000),(24006/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_99Checked, cell0_106Checked⟩

private def cell0_88 : Tree := .x (23477/1000) cell0_89 cell0_98
private theorem cell0_88Checked : cell0_88.check ⟨(22959/1000),(24006/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_89Checked, cell0_98Checked⟩

private def cell0_107 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),153⟩
private theorem cell0_107Checked : cell0_107.check ⟨(22959/1000),(24006/1000),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell0_87 : Tree := .i (030625/100000) cell0_88 cell0_107
private theorem cell0_87Checked : cell0_87.check ⟨(22959/1000),(24006/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_88Checked, cell0_107Checked⟩

private def cell0_108 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),136⟩
private theorem cell0_108Checked : cell0_108.check ⟨(22959/1000),(24006/1000),(05375/10000),1⟩ = true := by decide +kernel

private def cell0_86 : Tree := .i (05375/10000) cell0_87 cell0_108
private theorem cell0_86Checked : cell0_86.check ⟨(22959/1000),(24006/1000),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_87Checked, cell0_108Checked⟩

private def cell0_114 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),250⟩
private theorem cell0_114Checked : cell0_114.check ⟨(24006/1000),(24275/1000),75/1000,(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_115 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),251⟩
private theorem cell0_115Checked : cell0_115.check ⟨(24275/1000),(24547/1000),75/1000,(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_113 : Tree := .x (24275/1000) cell0_114 cell0_115
private theorem cell0_113Checked : cell0_113.check ⟨(24006/1000),(24547/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_114Checked, cell0_115Checked⟩

private def cell0_116 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),223⟩
private theorem cell0_116Checked : cell0_116.check ⟨(24006/1000),(24547/1000),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_112 : Tree := .i (0190625/1000000) cell0_113 cell0_116
private theorem cell0_112Checked : cell0_112.check ⟨(24006/1000),(24547/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_113Checked, cell0_116Checked⟩

private def cell0_119 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),251⟩
private theorem cell0_119Checked : cell0_119.check ⟨(24547/1000),(24822/1000),75/1000,(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_120 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),252⟩
private theorem cell0_120Checked : cell0_120.check ⟨(24822/1000),(251/10),75/1000,(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_118 : Tree := .x (24822/1000) cell0_119 cell0_120
private theorem cell0_118Checked : cell0_118.check ⟨(24547/1000),(251/10),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_119Checked, cell0_120Checked⟩

private def cell0_121 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),231⟩
private theorem cell0_121Checked : cell0_121.check ⟨(24547/1000),(251/10),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_117 : Tree := .i (0190625/1000000) cell0_118 cell0_121
private theorem cell0_117Checked : cell0_117.check ⟨(24547/1000),(251/10),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_118Checked, cell0_121Checked⟩

private def cell0_111 : Tree := .x (24547/1000) cell0_112 cell0_117
private theorem cell0_111Checked : cell0_111.check ⟨(24006/1000),(251/10),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_112Checked, cell0_117Checked⟩

private def cell0_122 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),160⟩
private theorem cell0_122Checked : cell0_122.check ⟨(24006/1000),(251/10),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell0_110 : Tree := .i (030625/100000) cell0_111 cell0_122
private theorem cell0_110Checked : cell0_110.check ⟨(24006/1000),(251/10),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_111Checked, cell0_122Checked⟩

private def cell0_123 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),140⟩
private theorem cell0_123Checked : cell0_123.check ⟨(24006/1000),(251/10),(05375/10000),1⟩ = true := by decide +kernel

private def cell0_109 : Tree := .i (05375/10000) cell0_110 cell0_123
private theorem cell0_109Checked : cell0_109.check ⟨(24006/1000),(251/10),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_110Checked, cell0_123Checked⟩

private def cell0_85 : Tree := .x (24006/1000) cell0_86 cell0_109
private theorem cell0_85Checked : cell0_85.check ⟨(22959/1000),(251/10),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_86Checked, cell0_109Checked⟩

private def cell0_1 : Tree := .x (22959/1000) cell0_2 cell0_85
private theorem cell0_1Checked : cell0_1.check ⟨21,(251/10),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_2Checked, cell0_85Checked⟩

private def cell0_131 : Tree := .leaf ⟨(0016/1000),(0492/1000),(0494/1000),(0484/1000),252⟩
private theorem cell0_131Checked : cell0_131.check ⟨(251/10),(25381/1000),75/1000,(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_132 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),252⟩
private theorem cell0_132Checked : cell0_132.check ⟨(25381/1000),(25666/1000),75/1000,(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_130 : Tree := .x (25381/1000) cell0_131 cell0_132
private theorem cell0_130Checked : cell0_130.check ⟨(251/10),(25666/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_131Checked, cell0_132Checked⟩

private def cell0_133 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),237⟩
private theorem cell0_133Checked : cell0_133.check ⟨(251/10),(25666/1000),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_129 : Tree := .i (0190625/1000000) cell0_130 cell0_133
private theorem cell0_129Checked : cell0_129.check ⟨(251/10),(25666/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_130Checked, cell0_133Checked⟩

private def cell0_136 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),252⟩
private theorem cell0_136Checked : cell0_136.check ⟨(25666/1000),(25953/1000),75/1000,(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_137 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),253⟩
private theorem cell0_137Checked : cell0_137.check ⟨(25953/1000),(26244/1000),75/1000,(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_135 : Tree := .x (25953/1000) cell0_136 cell0_137
private theorem cell0_135Checked : cell0_135.check ⟨(25666/1000),(26244/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_136Checked, cell0_137Checked⟩

private def cell0_138 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),241⟩
private theorem cell0_138Checked : cell0_138.check ⟨(25666/1000),(26244/1000),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_134 : Tree := .i (0190625/1000000) cell0_135 cell0_138
private theorem cell0_134Checked : cell0_134.check ⟨(25666/1000),(26244/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_135Checked, cell0_138Checked⟩

private def cell0_128 : Tree := .x (25666/1000) cell0_129 cell0_134
private theorem cell0_128Checked : cell0_128.check ⟨(251/10),(26244/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_129Checked, cell0_134Checked⟩

private def cell0_139 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),167⟩
private theorem cell0_139Checked : cell0_139.check ⟨(251/10),(26244/1000),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell0_127 : Tree := .i (030625/100000) cell0_128 cell0_139
private theorem cell0_127Checked : cell0_127.check ⟨(251/10),(26244/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_128Checked, cell0_139Checked⟩

private def cell0_144 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),253⟩
private theorem cell0_144Checked : cell0_144.check ⟨(26244/1000),(26538/1000),75/1000,(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_145 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),253⟩
private theorem cell0_145Checked : cell0_145.check ⟨(26538/1000),(26836/1000),75/1000,(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_143 : Tree := .x (26538/1000) cell0_144 cell0_145
private theorem cell0_143Checked : cell0_143.check ⟨(26244/1000),(26836/1000),75/1000,(0190625/1000000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_144Checked, cell0_145Checked⟩

private def cell0_146 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),244⟩
private theorem cell0_146Checked : cell0_146.check ⟨(26244/1000),(26836/1000),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_142 : Tree := .i (0190625/1000000) cell0_143 cell0_146
private theorem cell0_142Checked : cell0_142.check ⟨(26244/1000),(26836/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_143Checked, cell0_146Checked⟩

private def cell0_148 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),253⟩
private theorem cell0_148Checked : cell0_148.check ⟨(26836/1000),(27441/1000),75/1000,(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_149 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),247⟩
private theorem cell0_149Checked : cell0_149.check ⟨(26836/1000),(27441/1000),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_147 : Tree := .i (0190625/1000000) cell0_148 cell0_149
private theorem cell0_147Checked : cell0_147.check ⟨(26836/1000),(27441/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_148Checked, cell0_149Checked⟩

private def cell0_141 : Tree := .x (26836/1000) cell0_142 cell0_147
private theorem cell0_141Checked : cell0_141.check ⟨(26244/1000),(27441/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_142Checked, cell0_147Checked⟩

private def cell0_150 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),175⟩
private theorem cell0_150Checked : cell0_150.check ⟨(26244/1000),(27441/1000),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell0_140 : Tree := .i (030625/100000) cell0_141 cell0_150
private theorem cell0_140Checked : cell0_140.check ⟨(26244/1000),(27441/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_141Checked, cell0_150Checked⟩

private def cell0_126 : Tree := .x (26244/1000) cell0_127 cell0_140
private theorem cell0_126Checked : cell0_126.check ⟨(251/10),(27441/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_127Checked, cell0_140Checked⟩

private def cell0_151 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),146⟩
private theorem cell0_151Checked : cell0_151.check ⟨(251/10),(27441/1000),(05375/10000),1⟩ = true := by decide +kernel

private def cell0_125 : Tree := .i (05375/10000) cell0_126 cell0_151
private theorem cell0_125Checked : cell0_125.check ⟨(251/10),(27441/1000),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_126Checked, cell0_151Checked⟩

private def cell0_157 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),254⟩
private theorem cell0_157Checked : cell0_157.check ⟨(27441/1000),(2806/100),75/1000,(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_158 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),249⟩
private theorem cell0_158Checked : cell0_158.check ⟨(27441/1000),(2806/100),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_156 : Tree := .i (0190625/1000000) cell0_157 cell0_158
private theorem cell0_156Checked : cell0_156.check ⟨(27441/1000),(2806/100),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_157Checked, cell0_158Checked⟩

private def cell0_160 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),254⟩
private theorem cell0_160Checked : cell0_160.check ⟨(2806/100),(28692/1000),75/1000,(0190625/1000000)⟩ = true := by decide +kernel

private def cell0_161 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),250⟩
private theorem cell0_161Checked : cell0_161.check ⟨(2806/100),(28692/1000),(0190625/1000000),(030625/100000)⟩ = true := by decide +kernel

private def cell0_159 : Tree := .i (0190625/1000000) cell0_160 cell0_161
private theorem cell0_159Checked : cell0_159.check ⟨(2806/100),(28692/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_160Checked, cell0_161Checked⟩

private def cell0_155 : Tree := .x (2806/100) cell0_156 cell0_159
private theorem cell0_155Checked : cell0_155.check ⟨(27441/1000),(28692/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_156Checked, cell0_159Checked⟩

private def cell0_162 : Tree := .leaf ⟨(0017/1000),(0491/1000),(0494/1000),(0483/1000),183⟩
private theorem cell0_162Checked : cell0_162.check ⟨(27441/1000),(28692/1000),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell0_154 : Tree := .i (030625/100000) cell0_155 cell0_162
private theorem cell0_154Checked : cell0_154.check ⟨(27441/1000),(28692/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_155Checked, cell0_162Checked⟩

private def cell0_166 : Tree := .leaf ⟨(0018/1000),(0491/1000),(0493/1000),(0482/1000),251⟩
private theorem cell0_166Checked : cell0_166.check ⟨(28692/1000),(29014/1000),75/1000,(030625/100000)⟩ = true := by decide +kernel

private def cell0_167 : Tree := .leaf ⟨(0018/1000),(0491/1000),(0493/1000),(0482/1000),251⟩
private theorem cell0_167Checked : cell0_167.check ⟨(29014/1000),(29339/1000),75/1000,(030625/100000)⟩ = true := by decide +kernel

private def cell0_165 : Tree := .x (29014/1000) cell0_166 cell0_167
private theorem cell0_165Checked : cell0_165.check ⟨(28692/1000),(29339/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_166Checked, cell0_167Checked⟩

private def cell0_168 : Tree := .leaf ⟨(0018/1000),(0491/1000),(0493/1000),(0482/1000),252⟩
private theorem cell0_168Checked : cell0_168.check ⟨(29339/1000),30,75/1000,(030625/100000)⟩ = true := by decide +kernel

private def cell0_164 : Tree := .x (29339/1000) cell0_165 cell0_168
private theorem cell0_164Checked : cell0_164.check ⟨(28692/1000),30,75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_165Checked, cell0_168Checked⟩

private def cell0_169 : Tree := .leaf ⟨(0018/1000),(0491/1000),(0493/1000),(0482/1000),191⟩
private theorem cell0_169Checked : cell0_169.check ⟨(28692/1000),30,(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell0_163 : Tree := .i (030625/100000) cell0_164 cell0_169
private theorem cell0_163Checked : cell0_163.check ⟨(28692/1000),30,75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_164Checked, cell0_169Checked⟩

private def cell0_153 : Tree := .x (28692/1000) cell0_154 cell0_163
private theorem cell0_153Checked : cell0_153.check ⟨(27441/1000),30,75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_154Checked, cell0_163Checked⟩

private def cell0_170 : Tree := .leaf ⟨(0018/1000),(0491/1000),(0493/1000),(0482/1000),153⟩
private theorem cell0_170Checked : cell0_170.check ⟨(27441/1000),30,(05375/10000),1⟩ = true := by decide +kernel

private def cell0_152 : Tree := .i (05375/10000) cell0_153 cell0_170
private theorem cell0_152Checked : cell0_152.check ⟨(27441/1000),30,75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_153Checked, cell0_170Checked⟩

private def cell0_124 : Tree := .x (27441/1000) cell0_125 cell0_152
private theorem cell0_124Checked : cell0_124.check ⟨(251/10),30,75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_125Checked, cell0_152Checked⟩

def tree0 : Tree := .x (251/10) cell0_1 cell0_124
theorem valid0 : tree0.check ⟨21,30,75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_1Checked, cell0_124Checked⟩

private def cell1_7 : Tree := .leaf ⟨(0018/1000),(0491/1000),(0493/1000),(0482/1000),252⟩
private theorem cell1_7Checked : cell1_7.check ⟨30,(30657/1000),75/1000,(030625/100000)⟩ = true := by decide +kernel

private def cell1_8 : Tree := .leaf ⟨(0018/1000),(0491/1000),(0493/1000),(0482/1000),253⟩
private theorem cell1_8Checked : cell1_8.check ⟨(30657/1000),(31328/1000),75/1000,(030625/100000)⟩ = true := by decide +kernel

private def cell1_6 : Tree := .x (30657/1000) cell1_7 cell1_8
private theorem cell1_6Checked : cell1_6.check ⟨30,(31328/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_7Checked, cell1_8Checked⟩

private def cell1_9 : Tree := .leaf ⟨(0018/1000),(0491/1000),(0493/1000),(0482/1000),200⟩
private theorem cell1_9Checked : cell1_9.check ⟨30,(31328/1000),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell1_5 : Tree := .i (030625/100000) cell1_6 cell1_9
private theorem cell1_5Checked : cell1_5.check ⟨30,(31328/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_6Checked, cell1_9Checked⟩

private def cell1_12 : Tree := .leaf ⟨(0018/1000),(0491/1000),(0493/1000),(0482/1000),254⟩
private theorem cell1_12Checked : cell1_12.check ⟨(31328/1000),(32014/1000),75/1000,(030625/100000)⟩ = true := by decide +kernel

private def cell1_13 : Tree := .leaf ⟨(0019/1000),(049/100),(0493/1000),(0481/1000),254⟩
private theorem cell1_13Checked : cell1_13.check ⟨(32014/1000),(32715/1000),75/1000,(030625/100000)⟩ = true := by decide +kernel

private def cell1_11 : Tree := .x (32014/1000) cell1_12 cell1_13
private theorem cell1_11Checked : cell1_11.check ⟨(31328/1000),(32715/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_12Checked, cell1_13Checked⟩

private def cell1_14 : Tree := .leaf ⟨(0019/1000),(049/100),(0493/1000),(0481/1000),209⟩
private theorem cell1_14Checked : cell1_14.check ⟨(31328/1000),(32715/1000),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell1_10 : Tree := .i (030625/100000) cell1_11 cell1_14
private theorem cell1_10Checked : cell1_10.check ⟨(31328/1000),(32715/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_11Checked, cell1_14Checked⟩

private def cell1_4 : Tree := .x (31328/1000) cell1_5 cell1_10
private theorem cell1_4Checked : cell1_4.check ⟨30,(32715/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_5Checked, cell1_10Checked⟩

private def cell1_18 : Tree := .leaf ⟨(0019/1000),(049/100),(0493/1000),(0481/1000),254⟩
private theorem cell1_18Checked : cell1_18.check ⟨(32715/1000),(33431/1000),75/1000,(030625/100000)⟩ = true := by decide +kernel

private def cell1_19 : Tree := .leaf ⟨(0019/1000),(049/100),(0493/1000),(0481/1000),254⟩
private theorem cell1_19Checked : cell1_19.check ⟨(33431/1000),(34163/1000),75/1000,(030625/100000)⟩ = true := by decide +kernel

private def cell1_17 : Tree := .x (33431/1000) cell1_18 cell1_19
private theorem cell1_17Checked : cell1_17.check ⟨(32715/1000),(34163/1000),75/1000,(030625/100000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_18Checked, cell1_19Checked⟩

private def cell1_20 : Tree := .leaf ⟨(0019/1000),(049/100),(0493/1000),(0481/1000),218⟩
private theorem cell1_20Checked : cell1_20.check ⟨(32715/1000),(34163/1000),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell1_16 : Tree := .i (030625/100000) cell1_17 cell1_20
private theorem cell1_16Checked : cell1_16.check ⟨(32715/1000),(34163/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_17Checked, cell1_20Checked⟩

private def cell1_22 : Tree := .leaf ⟨(0019/1000),(049/100),(0493/1000),(0481/1000),255⟩
private theorem cell1_22Checked : cell1_22.check ⟨(34163/1000),(35676/1000),75/1000,(030625/100000)⟩ = true := by decide +kernel

private def cell1_23 : Tree := .leaf ⟨(0019/1000),(049/100),(0493/1000),(0481/1000),227⟩
private theorem cell1_23Checked : cell1_23.check ⟨(34163/1000),(35676/1000),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell1_21 : Tree := .i (030625/100000) cell1_22 cell1_23
private theorem cell1_21Checked : cell1_21.check ⟨(34163/1000),(35676/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_22Checked, cell1_23Checked⟩

private def cell1_15 : Tree := .x (34163/1000) cell1_16 cell1_21
private theorem cell1_15Checked : cell1_15.check ⟨(32715/1000),(35676/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_16Checked, cell1_21Checked⟩

private def cell1_3 : Tree := .x (32715/1000) cell1_4 cell1_15
private theorem cell1_3Checked : cell1_3.check ⟨30,(35676/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_4Checked, cell1_15Checked⟩

private def cell1_24 : Tree := .leaf ⟨(0019/1000),(049/100),(0493/1000),(0481/1000),163⟩
private theorem cell1_24Checked : cell1_24.check ⟨30,(35676/1000),(05375/10000),1⟩ = true := by decide +kernel

private def cell1_2 : Tree := .i (05375/10000) cell1_3 cell1_24
private theorem cell1_2Checked : cell1_2.check ⟨30,(35676/1000),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_3Checked, cell1_24Checked⟩

private def cell1_29 : Tree := .leaf ⟨(002/100),(049/100),(0492/1000),(048/100),255⟩
private theorem cell1_29Checked : cell1_29.check ⟨(35676/1000),(37256/1000),75/1000,(030625/100000)⟩ = true := by decide +kernel

private def cell1_30 : Tree := .leaf ⟨(002/100),(049/100),(0492/1000),(048/100),234⟩
private theorem cell1_30Checked : cell1_30.check ⟨(35676/1000),(37256/1000),(030625/100000),(05375/10000)⟩ = true := by decide +kernel

private def cell1_28 : Tree := .i (030625/100000) cell1_29 cell1_30
private theorem cell1_28Checked : cell1_28.check ⟨(35676/1000),(37256/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_29Checked, cell1_30Checked⟩

private def cell1_32 : Tree := .leaf ⟨(002/100),(049/100),(0492/1000),(048/100),239⟩
private theorem cell1_32Checked : cell1_32.check ⟨(37256/1000),(38072/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def cell1_33 : Tree := .leaf ⟨(002/100),(049/100),(0492/1000),(048/100),242⟩
private theorem cell1_33Checked : cell1_33.check ⟨(38072/1000),(38905/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def cell1_31 : Tree := .x (38072/1000) cell1_32 cell1_33
private theorem cell1_31Checked : cell1_31.check ⟨(37256/1000),(38905/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_32Checked, cell1_33Checked⟩

private def cell1_27 : Tree := .x (37256/1000) cell1_28 cell1_31
private theorem cell1_27Checked : cell1_27.check ⟨(35676/1000),(38905/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_28Checked, cell1_31Checked⟩

private def cell1_36 : Tree := .leaf ⟨(002/100),(049/100),(0492/1000),(048/100),244⟩
private theorem cell1_36Checked : cell1_36.check ⟨(38905/1000),(39757/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def cell1_37 : Tree := .leaf ⟨(0021/1000),(0489/1000),(0492/1000),(0479/1000),246⟩
private theorem cell1_37Checked : cell1_37.check ⟨(39757/1000),(40627/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def cell1_35 : Tree := .x (39757/1000) cell1_36 cell1_37
private theorem cell1_35Checked : cell1_35.check ⟨(38905/1000),(40627/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_36Checked, cell1_37Checked⟩

private def cell1_38 : Tree := .leaf ⟨(0021/1000),(0489/1000),(0492/1000),(0479/1000),248⟩
private theorem cell1_38Checked : cell1_38.check ⟨(40627/1000),(42426/1000),75/1000,(05375/10000)⟩ = true := by decide +kernel

private def cell1_34 : Tree := .x (40627/1000) cell1_35 cell1_38
private theorem cell1_34Checked : cell1_34.check ⟨(38905/1000),(42426/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_35Checked, cell1_38Checked⟩

private def cell1_26 : Tree := .x (38905/1000) cell1_27 cell1_34
private theorem cell1_26Checked : cell1_26.check ⟨(35676/1000),(42426/1000),75/1000,(05375/10000)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_27Checked, cell1_34Checked⟩

private def cell1_39 : Tree := .leaf ⟨(0021/1000),(0489/1000),(0492/1000),(0479/1000),174⟩
private theorem cell1_39Checked : cell1_39.check ⟨(35676/1000),(42426/1000),(05375/10000),1⟩ = true := by decide +kernel

private def cell1_25 : Tree := .i (05375/10000) cell1_26 cell1_39
private theorem cell1_25Checked : cell1_25.check ⟨(35676/1000),(42426/1000),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_26Checked, cell1_39Checked⟩

private def cell1_1 : Tree := .x (35676/1000) cell1_2 cell1_25
private theorem cell1_1Checked : cell1_1.check ⟨30,(42426/1000),75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_2Checked, cell1_25Checked⟩

private def cell1_40 : Tree := UpperMass.upperTree1
private theorem cell1_40Checked : cell1_40.check ⟨(42426/1000),60,75/1000,1⟩ = true := UpperMass.upperValid1

def tree1 : Tree := .x (42426/1000) cell1_1 cell1_40
theorem valid1 : tree1.check ⟨30,60,75/1000,1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_1Checked, cell1_40Checked⟩

def tree2 : Tree := UpperMass.upperTree2
theorem valid2 : tree2.check ⟨60,150,75/1000,1⟩ = true := UpperMass.upperValid2

def tree3 : Tree := UpperMass.upperTree3
theorem valid3 : tree3.check ⟨150,400,75/1000,1⟩ = true := UpperMass.upperValid3

def tree4 : Tree := UpperMass.upperTree4
theorem valid4 : tree4.check ⟨400,1000,75/1000,1⟩ = true := UpperMass.upperValid4

def tree5 : Tree := UpperMass.upperTree5
theorem valid5 : tree5.check ⟨1000,4000,75/1000,1⟩ = true := UpperMass.upperValid5

end Borcea.TenthCells
