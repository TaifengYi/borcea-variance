import Borcea.EndpointTenthScaledCells

namespace Borcea.TenthCells.TwentyThousand
set_option maxRecDepth 10000
set_option maxHeartbeats 0

/- Each leaf checks the rational product and integration bounds for its
closed mass and angular intervals. Internal nodes reuse the two leaf proofs. -/

private def cell0_13 : Tree := .leaf ⟨(3/100), (97/200), (489/1000), (471/1000), 236⟩
private theorem cell0_13Checked : cell0_13.checkAt 20000 ⟨(89/5), (178473/10000), (9/40), (607/2560)⟩ = true := by decide +kernel

private def cell0_14 : Tree := .leaf ⟨(3/100), (97/200), (489/1000), (471/1000), 237⟩
private theorem cell0_14Checked : cell0_14.checkAt 20000 ⟨(178473/10000), (178947/10000), (9/40), (607/2560)⟩ = true := by decide +kernel

private def cell0_12 : Tree := .x (178473/10000) cell0_13 cell0_14
private theorem cell0_12Checked : cell0_12.checkAt 20000 ⟨(89/5), (178947/10000), (9/40), (607/2560)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_13Checked, cell0_14Checked⟩

private def cell0_15 : Tree := .leaf ⟨(3/100), (97/200), (489/1000), (471/1000), 232⟩
private theorem cell0_15Checked : cell0_15.checkAt 20000 ⟨(89/5), (178947/10000), (607/2560), (319/1280)⟩ = true := by decide +kernel

private def cell0_11 : Tree := .i (607/2560) cell0_12 cell0_15
private theorem cell0_11Checked : cell0_11.checkAt 20000 ⟨(89/5), (178947/10000), (9/40), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_12Checked, cell0_15Checked⟩

private def cell0_18 : Tree := .leaf ⟨(3/100), (97/200), (489/1000), (471/1000), 237⟩
private theorem cell0_18Checked : cell0_18.checkAt 20000 ⟨(178947/10000), (179423/10000), (9/40), (607/2560)⟩ = true := by decide +kernel

private def cell0_19 : Tree := .leaf ⟨(3/100), (97/200), (489/1000), (471/1000), 238⟩
private theorem cell0_19Checked : cell0_19.checkAt 20000 ⟨(179423/10000), (1799/100), (9/40), (607/2560)⟩ = true := by decide +kernel

private def cell0_17 : Tree := .x (179423/10000) cell0_18 cell0_19
private theorem cell0_17Checked : cell0_17.checkAt 20000 ⟨(178947/10000), (1799/100), (9/40), (607/2560)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_18Checked, cell0_19Checked⟩

private def cell0_20 : Tree := .leaf ⟨(3/100), (97/200), (489/1000), (471/1000), 233⟩
private theorem cell0_20Checked : cell0_20.checkAt 20000 ⟨(178947/10000), (1799/100), (607/2560), (319/1280)⟩ = true := by decide +kernel

private def cell0_16 : Tree := .i (607/2560) cell0_17 cell0_20
private theorem cell0_16Checked : cell0_16.checkAt 20000 ⟨(178947/10000), (1799/100), (9/40), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_17Checked, cell0_20Checked⟩

private def cell0_10 : Tree := .x (178947/10000) cell0_11 cell0_16
private theorem cell0_10Checked : cell0_10.checkAt 20000 ⟨(89/5), (1799/100), (9/40), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_11Checked, cell0_16Checked⟩

private def cell0_23 : Tree := .leaf ⟨(3/100), (97/200), (489/1000), (471/1000), 226⟩
private theorem cell0_23Checked : cell0_23.checkAt 20000 ⟨(89/5), (178947/10000), (319/1280), (669/2560)⟩ = true := by decide +kernel

private def cell0_24 : Tree := .leaf ⟨(3/100), (97/200), (489/1000), (471/1000), 219⟩
private theorem cell0_24Checked : cell0_24.checkAt 20000 ⟨(89/5), (178947/10000), (669/2560), (35/128)⟩ = true := by decide +kernel

private def cell0_22 : Tree := .i (669/2560) cell0_23 cell0_24
private theorem cell0_22Checked : cell0_22.checkAt 20000 ⟨(89/5), (178947/10000), (319/1280), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_23Checked, cell0_24Checked⟩

private def cell0_25 : Tree := .leaf ⟨(3/100), (97/200), (489/1000), (471/1000), 222⟩
private theorem cell0_25Checked : cell0_25.checkAt 20000 ⟨(178947/10000), (1799/100), (319/1280), (35/128)⟩ = true := by decide +kernel

private def cell0_21 : Tree := .x (178947/10000) cell0_22 cell0_25
private theorem cell0_21Checked : cell0_21.checkAt 20000 ⟨(89/5), (1799/100), (319/1280), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_22Checked, cell0_25Checked⟩

private def cell0_9 : Tree := .i (319/1280) cell0_10 cell0_21
private theorem cell0_9Checked : cell0_9.checkAt 20000 ⟨(89/5), (1799/100), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_10Checked, cell0_21Checked⟩

private def cell0_31 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 239⟩
private theorem cell0_31Checked : cell0_31.checkAt 20000 ⟨(1799/100), (90189/5000), (9/40), (1183/5120)⟩ = true := by decide +kernel

private def cell0_32 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 237⟩
private theorem cell0_32Checked : cell0_32.checkAt 20000 ⟨(1799/100), (90189/5000), (1183/5120), (607/2560)⟩ = true := by decide +kernel

private def cell0_30 : Tree := .i (1183/5120) cell0_31 cell0_32
private theorem cell0_30Checked : cell0_30.checkAt 20000 ⟨(1799/100), (90189/5000), (9/40), (607/2560)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_31Checked, cell0_32Checked⟩

private def cell0_34 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 239⟩
private theorem cell0_34Checked : cell0_34.checkAt 20000 ⟨(90189/5000), (180857/10000), (9/40), (1183/5120)⟩ = true := by decide +kernel

private def cell0_35 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 238⟩
private theorem cell0_35Checked : cell0_35.checkAt 20000 ⟨(90189/5000), (180857/10000), (1183/5120), (607/2560)⟩ = true := by decide +kernel

private def cell0_33 : Tree := .i (1183/5120) cell0_34 cell0_35
private theorem cell0_33Checked : cell0_33.checkAt 20000 ⟨(90189/5000), (180857/10000), (9/40), (607/2560)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_34Checked, cell0_35Checked⟩

private def cell0_29 : Tree := .x (90189/5000) cell0_30 cell0_33
private theorem cell0_29Checked : cell0_29.checkAt 20000 ⟨(1799/100), (180857/10000), (9/40), (607/2560)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_30Checked, cell0_33Checked⟩

private def cell0_37 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 234⟩
private theorem cell0_37Checked : cell0_37.checkAt 20000 ⟨(1799/100), (90189/5000), (607/2560), (319/1280)⟩ = true := by decide +kernel

private def cell0_38 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 234⟩
private theorem cell0_38Checked : cell0_38.checkAt 20000 ⟨(90189/5000), (180857/10000), (607/2560), (319/1280)⟩ = true := by decide +kernel

private def cell0_36 : Tree := .x (90189/5000) cell0_37 cell0_38
private theorem cell0_36Checked : cell0_36.checkAt 20000 ⟨(1799/100), (180857/10000), (607/2560), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_37Checked, cell0_38Checked⟩

private def cell0_28 : Tree := .i (607/2560) cell0_29 cell0_36
private theorem cell0_28Checked : cell0_28.checkAt 20000 ⟨(1799/100), (180857/10000), (9/40), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_29Checked, cell0_36Checked⟩

private def cell0_42 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 240⟩
private theorem cell0_42Checked : cell0_42.checkAt 20000 ⟨(180857/10000), (90669/5000), (9/40), (1183/5120)⟩ = true := by decide +kernel

private def cell0_43 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 238⟩
private theorem cell0_43Checked : cell0_43.checkAt 20000 ⟨(180857/10000), (90669/5000), (1183/5120), (607/2560)⟩ = true := by decide +kernel

private def cell0_41 : Tree := .i (1183/5120) cell0_42 cell0_43
private theorem cell0_41Checked : cell0_41.checkAt 20000 ⟨(180857/10000), (90669/5000), (9/40), (607/2560)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_42Checked, cell0_43Checked⟩

private def cell0_44 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 239⟩
private theorem cell0_44Checked : cell0_44.checkAt 20000 ⟨(90669/5000), (9091/500), (9/40), (607/2560)⟩ = true := by decide +kernel

private def cell0_40 : Tree := .x (90669/5000) cell0_41 cell0_44
private theorem cell0_40Checked : cell0_40.checkAt 20000 ⟨(180857/10000), (9091/500), (9/40), (607/2560)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_41Checked, cell0_44Checked⟩

private def cell0_45 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 235⟩
private theorem cell0_45Checked : cell0_45.checkAt 20000 ⟨(180857/10000), (9091/500), (607/2560), (319/1280)⟩ = true := by decide +kernel

private def cell0_39 : Tree := .i (607/2560) cell0_40 cell0_45
private theorem cell0_39Checked : cell0_39.checkAt 20000 ⟨(180857/10000), (9091/500), (9/40), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_40Checked, cell0_45Checked⟩

private def cell0_27 : Tree := .x (180857/10000) cell0_28 cell0_39
private theorem cell0_27Checked : cell0_27.checkAt 20000 ⟨(1799/100), (9091/500), (9/40), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_28Checked, cell0_39Checked⟩

private def cell0_48 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 228⟩
private theorem cell0_48Checked : cell0_48.checkAt 20000 ⟨(1799/100), (180857/10000), (319/1280), (669/2560)⟩ = true := by decide +kernel

private def cell0_49 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 222⟩
private theorem cell0_49Checked : cell0_49.checkAt 20000 ⟨(1799/100), (180857/10000), (669/2560), (35/128)⟩ = true := by decide +kernel

private def cell0_47 : Tree := .i (669/2560) cell0_48 cell0_49
private theorem cell0_47Checked : cell0_47.checkAt 20000 ⟨(1799/100), (180857/10000), (319/1280), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_48Checked, cell0_49Checked⟩

private def cell0_51 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 230⟩
private theorem cell0_51Checked : cell0_51.checkAt 20000 ⟨(180857/10000), (9091/500), (319/1280), (669/2560)⟩ = true := by decide +kernel

private def cell0_52 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 224⟩
private theorem cell0_52Checked : cell0_52.checkAt 20000 ⟨(180857/10000), (9091/500), (669/2560), (35/128)⟩ = true := by decide +kernel

private def cell0_50 : Tree := .i (669/2560) cell0_51 cell0_52
private theorem cell0_50Checked : cell0_50.checkAt 20000 ⟨(180857/10000), (9091/500), (319/1280), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_51Checked, cell0_52Checked⟩

private def cell0_46 : Tree := .x (180857/10000) cell0_47 cell0_50
private theorem cell0_46Checked : cell0_46.checkAt 20000 ⟨(1799/100), (9091/500), (319/1280), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_47Checked, cell0_50Checked⟩

private def cell0_26 : Tree := .i (319/1280) cell0_27 cell0_46
private theorem cell0_26Checked : cell0_26.checkAt 20000 ⟨(1799/100), (9091/500), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_27Checked, cell0_46Checked⟩

private def cell0_8 : Tree := .x (1799/100) cell0_9 cell0_26
private theorem cell0_8Checked : cell0_8.checkAt 20000 ⟨(89/5), (9091/500), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_9Checked, cell0_26Checked⟩

private def cell0_55 : Tree := .leaf ⟨(3/100), (97/200), (489/1000), (471/1000), 204⟩
private theorem cell0_55Checked : cell0_55.checkAt 20000 ⟨(89/5), (1799/100), (35/128), (381/1280)⟩ = true := by decide +kernel

private def cell0_56 : Tree := .leaf ⟨(3/100), (97/200), (489/1000), (471/1000), 192⟩
private theorem cell0_56Checked : cell0_56.checkAt 20000 ⟨(89/5), (1799/100), (381/1280), (103/320)⟩ = true := by decide +kernel

private def cell0_54 : Tree := .i (381/1280) cell0_55 cell0_56
private theorem cell0_54Checked : cell0_54.checkAt 20000 ⟨(89/5), (1799/100), (35/128), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_55Checked, cell0_56Checked⟩

private def cell0_59 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 207⟩
private theorem cell0_59Checked : cell0_59.checkAt 20000 ⟨(1799/100), (180857/10000), (35/128), (381/1280)⟩ = true := by decide +kernel

private def cell0_60 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 209⟩
private theorem cell0_60Checked : cell0_60.checkAt 20000 ⟨(180857/10000), (9091/500), (35/128), (381/1280)⟩ = true := by decide +kernel

private def cell0_58 : Tree := .x (180857/10000) cell0_59 cell0_60
private theorem cell0_58Checked : cell0_58.checkAt 20000 ⟨(1799/100), (9091/500), (35/128), (381/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_59Checked, cell0_60Checked⟩

private def cell0_61 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 195⟩
private theorem cell0_61Checked : cell0_61.checkAt 20000 ⟨(1799/100), (9091/500), (381/1280), (103/320)⟩ = true := by decide +kernel

private def cell0_57 : Tree := .i (381/1280) cell0_58 cell0_61
private theorem cell0_57Checked : cell0_57.checkAt 20000 ⟨(1799/100), (9091/500), (35/128), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_58Checked, cell0_61Checked⟩

private def cell0_53 : Tree := .x (1799/100) cell0_54 cell0_57
private theorem cell0_53Checked : cell0_53.checkAt 20000 ⟨(89/5), (9091/500), (35/128), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_54Checked, cell0_57Checked⟩

private def cell0_7 : Tree := .i (35/128) cell0_8 cell0_53
private theorem cell0_7Checked : cell0_7.checkAt 20000 ⟨(89/5), (9091/500), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_8Checked, cell0_53Checked⟩

private def cell0_68 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 239⟩
private theorem cell0_68Checked : cell0_68.checkAt 20000 ⟨(9091/500), (182303/10000), (9/40), (607/2560)⟩ = true := by decide +kernel

private def cell0_69 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 240⟩
private theorem cell0_69Checked : cell0_69.checkAt 20000 ⟨(182303/10000), (182787/10000), (9/40), (607/2560)⟩ = true := by decide +kernel

private def cell0_67 : Tree := .x (182303/10000) cell0_68 cell0_69
private theorem cell0_67Checked : cell0_67.checkAt 20000 ⟨(9091/500), (182787/10000), (9/40), (607/2560)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_68Checked, cell0_69Checked⟩

private def cell0_70 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 236⟩
private theorem cell0_70Checked : cell0_70.checkAt 20000 ⟨(9091/500), (182787/10000), (607/2560), (319/1280)⟩ = true := by decide +kernel

private def cell0_66 : Tree := .i (607/2560) cell0_67 cell0_70
private theorem cell0_66Checked : cell0_66.checkAt 20000 ⟨(9091/500), (182787/10000), (9/40), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_67Checked, cell0_70Checked⟩

private def cell0_72 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 240⟩
private theorem cell0_72Checked : cell0_72.checkAt 20000 ⟨(182787/10000), (2297/125), (9/40), (607/2560)⟩ = true := by decide +kernel

private def cell0_73 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 237⟩
private theorem cell0_73Checked : cell0_73.checkAt 20000 ⟨(182787/10000), (2297/125), (607/2560), (319/1280)⟩ = true := by decide +kernel

private def cell0_71 : Tree := .i (607/2560) cell0_72 cell0_73
private theorem cell0_71Checked : cell0_71.checkAt 20000 ⟨(182787/10000), (2297/125), (9/40), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_72Checked, cell0_73Checked⟩

private def cell0_65 : Tree := .x (182787/10000) cell0_66 cell0_71
private theorem cell0_65Checked : cell0_65.checkAt 20000 ⟨(9091/500), (2297/125), (9/40), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_66Checked, cell0_71Checked⟩

private def cell0_75 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 226⟩
private theorem cell0_75Checked : cell0_75.checkAt 20000 ⟨(9091/500), (182787/10000), (319/1280), (35/128)⟩ = true := by decide +kernel

private def cell0_76 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 228⟩
private theorem cell0_76Checked : cell0_76.checkAt 20000 ⟨(182787/10000), (2297/125), (319/1280), (35/128)⟩ = true := by decide +kernel

private def cell0_74 : Tree := .x (182787/10000) cell0_75 cell0_76
private theorem cell0_74Checked : cell0_74.checkAt 20000 ⟨(9091/500), (2297/125), (319/1280), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_75Checked, cell0_76Checked⟩

private def cell0_64 : Tree := .i (319/1280) cell0_65 cell0_74
private theorem cell0_64Checked : cell0_64.checkAt 20000 ⟨(9091/500), (2297/125), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_65Checked, cell0_74Checked⟩

private def cell0_80 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 241⟩
private theorem cell0_80Checked : cell0_80.checkAt 20000 ⟨(2297/125), (92369/5000), (9/40), (607/2560)⟩ = true := by decide +kernel

private def cell0_81 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 238⟩
private theorem cell0_81Checked : cell0_81.checkAt 20000 ⟨(2297/125), (92369/5000), (607/2560), (319/1280)⟩ = true := by decide +kernel

private def cell0_79 : Tree := .i (607/2560) cell0_80 cell0_81
private theorem cell0_79Checked : cell0_79.checkAt 20000 ⟨(2297/125), (92369/5000), (9/40), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_80Checked, cell0_81Checked⟩

private def cell0_83 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 242⟩
private theorem cell0_83Checked : cell0_83.checkAt 20000 ⟨(92369/5000), (185721/10000), (9/40), (607/2560)⟩ = true := by decide +kernel

private def cell0_84 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 239⟩
private theorem cell0_84Checked : cell0_84.checkAt 20000 ⟨(92369/5000), (185721/10000), (607/2560), (319/1280)⟩ = true := by decide +kernel

private def cell0_82 : Tree := .i (607/2560) cell0_83 cell0_84
private theorem cell0_82Checked : cell0_82.checkAt 20000 ⟨(92369/5000), (185721/10000), (9/40), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_83Checked, cell0_84Checked⟩

private def cell0_78 : Tree := .x (92369/5000) cell0_79 cell0_82
private theorem cell0_78Checked : cell0_78.checkAt 20000 ⟨(2297/125), (185721/10000), (9/40), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_79Checked, cell0_82Checked⟩

private def cell0_86 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 230⟩
private theorem cell0_86Checked : cell0_86.checkAt 20000 ⟨(2297/125), (92369/5000), (319/1280), (35/128)⟩ = true := by decide +kernel

private def cell0_87 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 231⟩
private theorem cell0_87Checked : cell0_87.checkAt 20000 ⟨(92369/5000), (185721/10000), (319/1280), (35/128)⟩ = true := by decide +kernel

private def cell0_85 : Tree := .x (92369/5000) cell0_86 cell0_87
private theorem cell0_85Checked : cell0_85.checkAt 20000 ⟨(2297/125), (185721/10000), (319/1280), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_86Checked, cell0_87Checked⟩

private def cell0_77 : Tree := .i (319/1280) cell0_78 cell0_85
private theorem cell0_77Checked : cell0_77.checkAt 20000 ⟨(2297/125), (185721/10000), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_78Checked, cell0_85Checked⟩

private def cell0_63 : Tree := .x (2297/125) cell0_64 cell0_77
private theorem cell0_63Checked : cell0_63.checkAt 20000 ⟨(9091/500), (185721/10000), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_64Checked, cell0_77Checked⟩

private def cell0_90 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 212⟩
private theorem cell0_90Checked : cell0_90.checkAt 20000 ⟨(9091/500), (2297/125), (35/128), (381/1280)⟩ = true := by decide +kernel

private def cell0_91 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 199⟩
private theorem cell0_91Checked : cell0_91.checkAt 20000 ⟨(9091/500), (2297/125), (381/1280), (103/320)⟩ = true := by decide +kernel

private def cell0_89 : Tree := .i (381/1280) cell0_90 cell0_91
private theorem cell0_89Checked : cell0_89.checkAt 20000 ⟨(9091/500), (2297/125), (35/128), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_90Checked, cell0_91Checked⟩

private def cell0_93 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 217⟩
private theorem cell0_93Checked : cell0_93.checkAt 20000 ⟨(2297/125), (185721/10000), (35/128), (381/1280)⟩ = true := by decide +kernel

private def cell0_94 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 203⟩
private theorem cell0_94Checked : cell0_94.checkAt 20000 ⟨(2297/125), (185721/10000), (381/1280), (103/320)⟩ = true := by decide +kernel

private def cell0_92 : Tree := .i (381/1280) cell0_93 cell0_94
private theorem cell0_92Checked : cell0_92.checkAt 20000 ⟨(2297/125), (185721/10000), (35/128), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_93Checked, cell0_94Checked⟩

private def cell0_88 : Tree := .x (2297/125) cell0_89 cell0_92
private theorem cell0_88Checked : cell0_88.checkAt 20000 ⟨(9091/500), (185721/10000), (35/128), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_89Checked, cell0_92Checked⟩

private def cell0_62 : Tree := .i (35/128) cell0_63 cell0_88
private theorem cell0_62Checked : cell0_62.checkAt 20000 ⟨(9091/500), (185721/10000), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_63Checked, cell0_88Checked⟩

private def cell0_6 : Tree := .x (9091/500) cell0_7 cell0_62
private theorem cell0_6Checked : cell0_6.checkAt 20000 ⟨(89/5), (185721/10000), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_7Checked, cell0_62Checked⟩

private def cell0_98 : Tree := .leaf ⟨(3/100), (97/200), (489/1000), (471/1000), 177⟩
private theorem cell0_98Checked : cell0_98.checkAt 20000 ⟨(89/5), (1799/100), (103/320), (237/640)⟩ = true := by decide +kernel

private def cell0_99 : Tree := .leaf ⟨(3/100), (97/200), (489/1000), (471/1000), 167⟩
private theorem cell0_99Checked : cell0_99.checkAt 20000 ⟨(89/5), (1799/100), (237/640), (67/160)⟩ = true := by decide +kernel

private def cell0_97 : Tree := .i (237/640) cell0_98 cell0_99
private theorem cell0_97Checked : cell0_97.checkAt 20000 ⟨(89/5), (1799/100), (103/320), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_98Checked, cell0_99Checked⟩

private def cell0_101 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 179⟩
private theorem cell0_101Checked : cell0_101.checkAt 20000 ⟨(1799/100), (9091/500), (103/320), (237/640)⟩ = true := by decide +kernel

private def cell0_102 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 169⟩
private theorem cell0_102Checked : cell0_102.checkAt 20000 ⟨(1799/100), (9091/500), (237/640), (67/160)⟩ = true := by decide +kernel

private def cell0_100 : Tree := .i (237/640) cell0_101 cell0_102
private theorem cell0_100Checked : cell0_100.checkAt 20000 ⟨(1799/100), (9091/500), (103/320), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_101Checked, cell0_102Checked⟩

private def cell0_96 : Tree := .x (1799/100) cell0_97 cell0_100
private theorem cell0_96Checked : cell0_96.checkAt 20000 ⟨(89/5), (9091/500), (103/320), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_97Checked, cell0_100Checked⟩

private def cell0_105 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 181⟩
private theorem cell0_105Checked : cell0_105.checkAt 20000 ⟨(9091/500), (2297/125), (103/320), (237/640)⟩ = true := by decide +kernel

private def cell0_106 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 184⟩
private theorem cell0_106Checked : cell0_106.checkAt 20000 ⟨(2297/125), (185721/10000), (103/320), (237/640)⟩ = true := by decide +kernel

private def cell0_104 : Tree := .x (2297/125) cell0_105 cell0_106
private theorem cell0_104Checked : cell0_104.checkAt 20000 ⟨(9091/500), (185721/10000), (103/320), (237/640)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_105Checked, cell0_106Checked⟩

private def cell0_107 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 172⟩
private theorem cell0_107Checked : cell0_107.checkAt 20000 ⟨(9091/500), (185721/10000), (237/640), (67/160)⟩ = true := by decide +kernel

private def cell0_103 : Tree := .i (237/640) cell0_104 cell0_107
private theorem cell0_103Checked : cell0_103.checkAt 20000 ⟨(9091/500), (185721/10000), (103/320), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_104Checked, cell0_107Checked⟩

private def cell0_95 : Tree := .x (9091/500) cell0_96 cell0_103
private theorem cell0_95Checked : cell0_95.checkAt 20000 ⟨(89/5), (185721/10000), (103/320), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_96Checked, cell0_103Checked⟩

private def cell0_5 : Tree := .i (103/320) cell0_6 cell0_95
private theorem cell0_5Checked : cell0_5.checkAt 20000 ⟨(89/5), (185721/10000), (9/40), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_6Checked, cell0_95Checked⟩

private def cell0_110 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 156⟩
private theorem cell0_110Checked : cell0_110.checkAt 20000 ⟨(89/5), (9091/500), (67/160), (33/64)⟩ = true := by decide +kernel

private def cell0_111 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 149⟩
private theorem cell0_111Checked : cell0_111.checkAt 20000 ⟨(89/5), (9091/500), (33/64), (49/80)⟩ = true := by decide +kernel

private def cell0_109 : Tree := .i (33/64) cell0_110 cell0_111
private theorem cell0_109Checked : cell0_109.checkAt 20000 ⟨(89/5), (9091/500), (67/160), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_110Checked, cell0_111Checked⟩

private def cell0_113 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 159⟩
private theorem cell0_113Checked : cell0_113.checkAt 20000 ⟨(9091/500), (185721/10000), (67/160), (33/64)⟩ = true := by decide +kernel

private def cell0_114 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 151⟩
private theorem cell0_114Checked : cell0_114.checkAt 20000 ⟨(9091/500), (185721/10000), (33/64), (49/80)⟩ = true := by decide +kernel

private def cell0_112 : Tree := .i (33/64) cell0_113 cell0_114
private theorem cell0_112Checked : cell0_112.checkAt 20000 ⟨(9091/500), (185721/10000), (67/160), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_113Checked, cell0_114Checked⟩

private def cell0_108 : Tree := .x (9091/500) cell0_109 cell0_112
private theorem cell0_108Checked : cell0_108.checkAt 20000 ⟨(89/5), (185721/10000), (67/160), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_109Checked, cell0_112Checked⟩

private def cell0_4 : Tree := .i (67/160) cell0_5 cell0_108
private theorem cell0_4Checked : cell0_4.checkAt 20000 ⟨(89/5), (185721/10000), (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_5Checked, cell0_108Checked⟩

private def cell0_122 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 240⟩
private theorem cell0_122Checked : cell0_122.checkAt 20000 ⟨(185721/10000), (186709/10000), (9/40), (319/1280)⟩ = true := by decide +kernel

private def cell0_123 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 241⟩
private theorem cell0_123Checked : cell0_123.checkAt 20000 ⟨(186709/10000), (187703/10000), (9/40), (319/1280)⟩ = true := by decide +kernel

private def cell0_121 : Tree := .x (186709/10000) cell0_122 cell0_123
private theorem cell0_121Checked : cell0_121.checkAt 20000 ⟨(185721/10000), (187703/10000), (9/40), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_122Checked, cell0_123Checked⟩

private def cell0_124 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 232⟩
private theorem cell0_124Checked : cell0_124.checkAt 20000 ⟨(185721/10000), (187703/10000), (319/1280), (35/128)⟩ = true := by decide +kernel

private def cell0_120 : Tree := .i (319/1280) cell0_121 cell0_124
private theorem cell0_120Checked : cell0_120.checkAt 20000 ⟨(185721/10000), (187703/10000), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_121Checked, cell0_124Checked⟩

private def cell0_127 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 241⟩
private theorem cell0_127Checked : cell0_127.checkAt 20000 ⟨(187703/10000), (94351/5000), (9/40), (319/1280)⟩ = true := by decide +kernel

private def cell0_128 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 242⟩
private theorem cell0_128Checked : cell0_128.checkAt 20000 ⟨(94351/5000), (94853/5000), (9/40), (319/1280)⟩ = true := by decide +kernel

private def cell0_126 : Tree := .x (94351/5000) cell0_127 cell0_128
private theorem cell0_126Checked : cell0_126.checkAt 20000 ⟨(187703/10000), (94853/5000), (9/40), (319/1280)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_127Checked, cell0_128Checked⟩

private def cell0_129 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 235⟩
private theorem cell0_129Checked : cell0_129.checkAt 20000 ⟨(187703/10000), (94853/5000), (319/1280), (35/128)⟩ = true := by decide +kernel

private def cell0_125 : Tree := .i (319/1280) cell0_126 cell0_129
private theorem cell0_125Checked : cell0_125.checkAt 20000 ⟨(187703/10000), (94853/5000), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_126Checked, cell0_129Checked⟩

private def cell0_119 : Tree := .x (187703/10000) cell0_120 cell0_125
private theorem cell0_119Checked : cell0_119.checkAt 20000 ⟨(185721/10000), (94853/5000), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_120Checked, cell0_125Checked⟩

private def cell0_132 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 221⟩
private theorem cell0_132Checked : cell0_132.checkAt 20000 ⟨(185721/10000), (187703/10000), (35/128), (381/1280)⟩ = true := by decide +kernel

private def cell0_133 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 207⟩
private theorem cell0_133Checked : cell0_133.checkAt 20000 ⟨(185721/10000), (187703/10000), (381/1280), (103/320)⟩ = true := by decide +kernel

private def cell0_131 : Tree := .i (381/1280) cell0_132 cell0_133
private theorem cell0_131Checked : cell0_131.checkAt 20000 ⟨(185721/10000), (187703/10000), (35/128), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_132Checked, cell0_133Checked⟩

private def cell0_134 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 212⟩
private theorem cell0_134Checked : cell0_134.checkAt 20000 ⟨(187703/10000), (94853/5000), (35/128), (103/320)⟩ = true := by decide +kernel

private def cell0_130 : Tree := .x (187703/10000) cell0_131 cell0_134
private theorem cell0_130Checked : cell0_130.checkAt 20000 ⟨(185721/10000), (94853/5000), (35/128), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_131Checked, cell0_134Checked⟩

private def cell0_118 : Tree := .i (35/128) cell0_119 cell0_130
private theorem cell0_118Checked : cell0_118.checkAt 20000 ⟨(185721/10000), (94853/5000), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_119Checked, cell0_130Checked⟩

private def cell0_138 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 243⟩
private theorem cell0_138Checked : cell0_138.checkAt 20000 ⟨(94853/5000), (19173/1000), (9/40), (319/1280)⟩ = true := by decide +kernel

private def cell0_139 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 237⟩
private theorem cell0_139Checked : cell0_139.checkAt 20000 ⟨(94853/5000), (19173/1000), (319/1280), (35/128)⟩ = true := by decide +kernel

private def cell0_137 : Tree := .i (319/1280) cell0_138 cell0_139
private theorem cell0_137Checked : cell0_137.checkAt 20000 ⟨(94853/5000), (19173/1000), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_138Checked, cell0_139Checked⟩

private def cell0_141 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 244⟩
private theorem cell0_141Checked : cell0_141.checkAt 20000 ⟨(19173/1000), (12111/625), (9/40), (319/1280)⟩ = true := by decide +kernel

private def cell0_142 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 239⟩
private theorem cell0_142Checked : cell0_142.checkAt 20000 ⟨(19173/1000), (12111/625), (319/1280), (35/128)⟩ = true := by decide +kernel

private def cell0_140 : Tree := .i (319/1280) cell0_141 cell0_142
private theorem cell0_140Checked : cell0_140.checkAt 20000 ⟨(19173/1000), (12111/625), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_141Checked, cell0_142Checked⟩

private def cell0_136 : Tree := .x (19173/1000) cell0_137 cell0_140
private theorem cell0_136Checked : cell0_136.checkAt 20000 ⟨(94853/5000), (12111/625), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_137Checked, cell0_140Checked⟩

private def cell0_144 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 216⟩
private theorem cell0_144Checked : cell0_144.checkAt 20000 ⟨(94853/5000), (19173/1000), (35/128), (103/320)⟩ = true := by decide +kernel

private def cell0_145 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 220⟩
private theorem cell0_145Checked : cell0_145.checkAt 20000 ⟨(19173/1000), (12111/625), (35/128), (103/320)⟩ = true := by decide +kernel

private def cell0_143 : Tree := .x (19173/1000) cell0_144 cell0_145
private theorem cell0_143Checked : cell0_143.checkAt 20000 ⟨(94853/5000), (12111/625), (35/128), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_144Checked, cell0_145Checked⟩

private def cell0_135 : Tree := .i (35/128) cell0_136 cell0_143
private theorem cell0_135Checked : cell0_135.checkAt 20000 ⟨(94853/5000), (12111/625), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_136Checked, cell0_143Checked⟩

private def cell0_117 : Tree := .x (94853/5000) cell0_118 cell0_135
private theorem cell0_117Checked : cell0_117.checkAt 20000 ⟨(185721/10000), (12111/625), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_118Checked, cell0_135Checked⟩

private def cell0_148 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 188⟩
private theorem cell0_148Checked : cell0_148.checkAt 20000 ⟨(185721/10000), (94853/5000), (103/320), (237/640)⟩ = true := by decide +kernel

private def cell0_149 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 176⟩
private theorem cell0_149Checked : cell0_149.checkAt 20000 ⟨(185721/10000), (94853/5000), (237/640), (67/160)⟩ = true := by decide +kernel

private def cell0_147 : Tree := .i (237/640) cell0_148 cell0_149
private theorem cell0_147Checked : cell0_147.checkAt 20000 ⟨(185721/10000), (94853/5000), (103/320), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_148Checked, cell0_149Checked⟩

private def cell0_151 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 194⟩
private theorem cell0_151Checked : cell0_151.checkAt 20000 ⟨(94853/5000), (12111/625), (103/320), (237/640)⟩ = true := by decide +kernel

private def cell0_152 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 181⟩
private theorem cell0_152Checked : cell0_152.checkAt 20000 ⟨(94853/5000), (12111/625), (237/640), (67/160)⟩ = true := by decide +kernel

private def cell0_150 : Tree := .i (237/640) cell0_151 cell0_152
private theorem cell0_150Checked : cell0_150.checkAt 20000 ⟨(94853/5000), (12111/625), (103/320), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_151Checked, cell0_152Checked⟩

private def cell0_146 : Tree := .x (94853/5000) cell0_147 cell0_150
private theorem cell0_146Checked : cell0_146.checkAt 20000 ⟨(185721/10000), (12111/625), (103/320), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_147Checked, cell0_150Checked⟩

private def cell0_116 : Tree := .i (103/320) cell0_117 cell0_146
private theorem cell0_116Checked : cell0_116.checkAt 20000 ⟨(185721/10000), (12111/625), (9/40), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_117Checked, cell0_146Checked⟩

private def cell0_155 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 162⟩
private theorem cell0_155Checked : cell0_155.checkAt 20000 ⟨(185721/10000), (94853/5000), (67/160), (33/64)⟩ = true := by decide +kernel

private def cell0_156 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 154⟩
private theorem cell0_156Checked : cell0_156.checkAt 20000 ⟨(185721/10000), (94853/5000), (33/64), (49/80)⟩ = true := by decide +kernel

private def cell0_154 : Tree := .i (33/64) cell0_155 cell0_156
private theorem cell0_154Checked : cell0_154.checkAt 20000 ⟨(185721/10000), (94853/5000), (67/160), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_155Checked, cell0_156Checked⟩

private def cell0_158 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 165⟩
private theorem cell0_158Checked : cell0_158.checkAt 20000 ⟨(94853/5000), (12111/625), (67/160), (33/64)⟩ = true := by decide +kernel

private def cell0_159 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 157⟩
private theorem cell0_159Checked : cell0_159.checkAt 20000 ⟨(94853/5000), (12111/625), (33/64), (49/80)⟩ = true := by decide +kernel

private def cell0_157 : Tree := .i (33/64) cell0_158 cell0_159
private theorem cell0_157Checked : cell0_157.checkAt 20000 ⟨(94853/5000), (12111/625), (67/160), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_158Checked, cell0_159Checked⟩

private def cell0_153 : Tree := .x (94853/5000) cell0_154 cell0_157
private theorem cell0_153Checked : cell0_153.checkAt 20000 ⟨(185721/10000), (12111/625), (67/160), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_154Checked, cell0_157Checked⟩

private def cell0_115 : Tree := .i (67/160) cell0_116 cell0_153
private theorem cell0_115Checked : cell0_115.checkAt 20000 ⟨(185721/10000), (12111/625), (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_116Checked, cell0_153Checked⟩

private def cell0_3 : Tree := .x (185721/10000) cell0_4 cell0_115
private theorem cell0_3Checked : cell0_3.checkAt 20000 ⟨(89/5), (12111/625), (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_4Checked, cell0_115Checked⟩

private def cell0_161 : Tree := .leaf ⟨(31/1000), (121/250), (61/125), (47/100), 136⟩
private theorem cell0_161Checked : cell0_161.checkAt 20000 ⟨(89/5), (185721/10000), (49/80), 1⟩ = true := by decide +kernel

private def cell0_162 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 139⟩
private theorem cell0_162Checked : cell0_162.checkAt 20000 ⟨(185721/10000), (12111/625), (49/80), 1⟩ = true := by decide +kernel

private def cell0_160 : Tree := .x (185721/10000) cell0_161 cell0_162
private theorem cell0_160Checked : cell0_160.checkAt 20000 ⟨(89/5), (12111/625), (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_161Checked, cell0_162Checked⟩

private def cell0_2 : Tree := .i (49/80) cell0_3 cell0_160
private theorem cell0_2Checked : cell0_2.checkAt 20000 ⟨(89/5), (12111/625), (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_3Checked, cell0_160Checked⟩

private def cell0_171 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 245⟩
private theorem cell0_171Checked : cell0_171.checkAt 20000 ⟨(12111/625), (48961/2500), (9/40), (319/1280)⟩ = true := by decide +kernel

private def cell0_172 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 241⟩
private theorem cell0_172Checked : cell0_172.checkAt 20000 ⟨(12111/625), (48961/2500), (319/1280), (35/128)⟩ = true := by decide +kernel

private def cell0_170 : Tree := .i (319/1280) cell0_171 cell0_172
private theorem cell0_170Checked : cell0_170.checkAt 20000 ⟨(12111/625), (48961/2500), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_171Checked, cell0_172Checked⟩

private def cell0_173 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 242⟩
private theorem cell0_173Checked : cell0_173.checkAt 20000 ⟨(48961/2500), (98967/5000), (9/40), (35/128)⟩ = true := by decide +kernel

private def cell0_169 : Tree := .x (48961/2500) cell0_170 cell0_173
private theorem cell0_169Checked : cell0_169.checkAt 20000 ⟨(12111/625), (98967/5000), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_170Checked, cell0_173Checked⟩

private def cell0_174 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 224⟩
private theorem cell0_174Checked : cell0_174.checkAt 20000 ⟨(12111/625), (98967/5000), (35/128), (103/320)⟩ = true := by decide +kernel

private def cell0_168 : Tree := .i (35/128) cell0_169 cell0_174
private theorem cell0_168Checked : cell0_168.checkAt 20000 ⟨(12111/625), (98967/5000), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_169Checked, cell0_174Checked⟩

private def cell0_177 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 243⟩
private theorem cell0_177Checked : cell0_177.checkAt 20000 ⟨(98967/5000), (100023/5000), (9/40), (35/128)⟩ = true := by decide +kernel

private def cell0_178 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 244⟩
private theorem cell0_178Checked : cell0_178.checkAt 20000 ⟨(100023/5000), (202181/10000), (9/40), (35/128)⟩ = true := by decide +kernel

private def cell0_176 : Tree := .x (100023/5000) cell0_177 cell0_178
private theorem cell0_176Checked : cell0_176.checkAt 20000 ⟨(98967/5000), (202181/10000), (9/40), (35/128)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_177Checked, cell0_178Checked⟩

private def cell0_179 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 230⟩
private theorem cell0_179Checked : cell0_179.checkAt 20000 ⟨(98967/5000), (202181/10000), (35/128), (103/320)⟩ = true := by decide +kernel

private def cell0_175 : Tree := .i (35/128) cell0_176 cell0_179
private theorem cell0_175Checked : cell0_175.checkAt 20000 ⟨(98967/5000), (202181/10000), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_176Checked, cell0_179Checked⟩

private def cell0_167 : Tree := .x (98967/5000) cell0_168 cell0_175
private theorem cell0_167Checked : cell0_167.checkAt 20000 ⟨(12111/625), (202181/10000), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_168Checked, cell0_175Checked⟩

private def cell0_182 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 201⟩
private theorem cell0_182Checked : cell0_182.checkAt 20000 ⟨(12111/625), (98967/5000), (103/320), (237/640)⟩ = true := by decide +kernel

private def cell0_183 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 186⟩
private theorem cell0_183Checked : cell0_183.checkAt 20000 ⟨(12111/625), (98967/5000), (237/640), (67/160)⟩ = true := by decide +kernel

private def cell0_181 : Tree := .i (237/640) cell0_182 cell0_183
private theorem cell0_181Checked : cell0_181.checkAt 20000 ⟨(12111/625), (98967/5000), (103/320), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_182Checked, cell0_183Checked⟩

private def cell0_184 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 191⟩
private theorem cell0_184Checked : cell0_184.checkAt 20000 ⟨(98967/5000), (202181/10000), (103/320), (67/160)⟩ = true := by decide +kernel

private def cell0_180 : Tree := .x (98967/5000) cell0_181 cell0_184
private theorem cell0_180Checked : cell0_180.checkAt 20000 ⟨(12111/625), (202181/10000), (103/320), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_181Checked, cell0_184Checked⟩

private def cell0_166 : Tree := .i (103/320) cell0_167 cell0_180
private theorem cell0_166Checked : cell0_166.checkAt 20000 ⟨(12111/625), (202181/10000), (9/40), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_167Checked, cell0_180Checked⟩

private def cell0_188 : Tree := .leaf ⟨(33/1000), (121/250), (61/125), (117/250), 245⟩
private theorem cell0_188Checked : cell0_188.checkAt 20000 ⟨(202181/10000), (206519/10000), (9/40), (35/128)⟩ = true := by decide +kernel

private def cell0_189 : Tree := .leaf ⟨(33/1000), (121/250), (61/125), (117/250), 235⟩
private theorem cell0_189Checked : cell0_189.checkAt 20000 ⟨(202181/10000), (206519/10000), (35/128), (103/320)⟩ = true := by decide +kernel

private def cell0_187 : Tree := .i (35/128) cell0_188 cell0_189
private theorem cell0_187Checked : cell0_187.checkAt 20000 ⟨(202181/10000), (206519/10000), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_188Checked, cell0_189Checked⟩

private def cell0_191 : Tree := .leaf ⟨(33/1000), (121/250), (61/125), (117/250), 247⟩
private theorem cell0_191Checked : cell0_191.checkAt 20000 ⟨(206519/10000), (4219/200), (9/40), (35/128)⟩ = true := by decide +kernel

private def cell0_192 : Tree := .leaf ⟨(33/1000), (121/250), (61/125), (117/250), 239⟩
private theorem cell0_192Checked : cell0_192.checkAt 20000 ⟨(206519/10000), (4219/200), (35/128), (103/320)⟩ = true := by decide +kernel

private def cell0_190 : Tree := .i (35/128) cell0_191 cell0_192
private theorem cell0_190Checked : cell0_190.checkAt 20000 ⟨(206519/10000), (4219/200), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_191Checked, cell0_192Checked⟩

private def cell0_186 : Tree := .x (206519/10000) cell0_187 cell0_190
private theorem cell0_186Checked : cell0_186.checkAt 20000 ⟨(202181/10000), (4219/200), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_187Checked, cell0_190Checked⟩

private def cell0_194 : Tree := .leaf ⟨(33/1000), (121/250), (61/125), (117/250), 196⟩
private theorem cell0_194Checked : cell0_194.checkAt 20000 ⟨(202181/10000), (206519/10000), (103/320), (67/160)⟩ = true := by decide +kernel

private def cell0_195 : Tree := .leaf ⟨(33/1000), (121/250), (61/125), (117/250), 202⟩
private theorem cell0_195Checked : cell0_195.checkAt 20000 ⟨(206519/10000), (4219/200), (103/320), (67/160)⟩ = true := by decide +kernel

private def cell0_193 : Tree := .x (206519/10000) cell0_194 cell0_195
private theorem cell0_193Checked : cell0_193.checkAt 20000 ⟨(202181/10000), (4219/200), (103/320), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_194Checked, cell0_195Checked⟩

private def cell0_185 : Tree := .i (103/320) cell0_186 cell0_193
private theorem cell0_185Checked : cell0_185.checkAt 20000 ⟨(202181/10000), (4219/200), (9/40), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_186Checked, cell0_193Checked⟩

private def cell0_165 : Tree := .x (202181/10000) cell0_166 cell0_185
private theorem cell0_165Checked : cell0_165.checkAt 20000 ⟨(12111/625), (4219/200), (9/40), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_166Checked, cell0_185Checked⟩

private def cell0_198 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 170⟩
private theorem cell0_198Checked : cell0_198.checkAt 20000 ⟨(12111/625), (202181/10000), (67/160), (33/64)⟩ = true := by decide +kernel

private def cell0_199 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 160⟩
private theorem cell0_199Checked : cell0_199.checkAt 20000 ⟨(12111/625), (202181/10000), (33/64), (49/80)⟩ = true := by decide +kernel

private def cell0_197 : Tree := .i (33/64) cell0_198 cell0_199
private theorem cell0_197Checked : cell0_197.checkAt 20000 ⟨(12111/625), (202181/10000), (67/160), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_198Checked, cell0_199Checked⟩

private def cell0_201 : Tree := .leaf ⟨(33/1000), (121/250), (61/125), (117/250), 177⟩
private theorem cell0_201Checked : cell0_201.checkAt 20000 ⟨(202181/10000), (4219/200), (67/160), (33/64)⟩ = true := by decide +kernel

private def cell0_202 : Tree := .leaf ⟨(33/1000), (121/250), (61/125), (117/250), 166⟩
private theorem cell0_202Checked : cell0_202.checkAt 20000 ⟨(202181/10000), (4219/200), (33/64), (49/80)⟩ = true := by decide +kernel

private def cell0_200 : Tree := .i (33/64) cell0_201 cell0_202
private theorem cell0_200Checked : cell0_200.checkAt 20000 ⟨(202181/10000), (4219/200), (67/160), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_201Checked, cell0_202Checked⟩

private def cell0_196 : Tree := .x (202181/10000) cell0_197 cell0_200
private theorem cell0_196Checked : cell0_196.checkAt 20000 ⟨(12111/625), (4219/200), (67/160), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_197Checked, cell0_200Checked⟩

private def cell0_164 : Tree := .i (67/160) cell0_165 cell0_196
private theorem cell0_164Checked : cell0_164.checkAt 20000 ⟨(12111/625), (4219/200), (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_165Checked, cell0_196Checked⟩

private def cell0_204 : Tree := .leaf ⟨(4/125), (121/250), (61/125), (469/1000), 143⟩
private theorem cell0_204Checked : cell0_204.checkAt 20000 ⟨(12111/625), (202181/10000), (49/80), 1⟩ = true := by decide +kernel

private def cell0_205 : Tree := .leaf ⟨(33/1000), (121/250), (61/125), (117/250), 146⟩
private theorem cell0_205Checked : cell0_205.checkAt 20000 ⟨(202181/10000), (4219/200), (49/80), 1⟩ = true := by decide +kernel

private def cell0_203 : Tree := .x (202181/10000) cell0_204 cell0_205
private theorem cell0_203Checked : cell0_203.checkAt 20000 ⟨(12111/625), (4219/200), (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_204Checked, cell0_205Checked⟩

private def cell0_163 : Tree := .i (49/80) cell0_164 cell0_203
private theorem cell0_163Checked : cell0_163.checkAt 20000 ⟨(12111/625), (4219/200), (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_164Checked, cell0_203Checked⟩

private def cell0_1 : Tree := .x (12111/625) cell0_2 cell0_163
private theorem cell0_1Checked : cell0_1.checkAt 20000 ⟨(89/5), (4219/200), (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_2Checked, cell0_163Checked⟩

private def cell0_213 : Tree := .leaf ⟨(33/1000), (121/250), (61/125), (117/250), 248⟩
private theorem cell0_213Checked : cell0_213.checkAt 20000 ⟨(4219/200), (53869/2500), (9/40), (35/128)⟩ = true := by decide +kernel

private def cell0_214 : Tree := .leaf ⟨(33/1000), (121/250), (61/125), (117/250), 242⟩
private theorem cell0_214Checked : cell0_214.checkAt 20000 ⟨(4219/200), (53869/2500), (35/128), (103/320)⟩ = true := by decide +kernel

private def cell0_212 : Tree := .i (35/128) cell0_213 cell0_214
private theorem cell0_212Checked : cell0_212.checkAt 20000 ⟨(4219/200), (53869/2500), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_213Checked, cell0_214Checked⟩

private def cell0_215 : Tree := .leaf ⟨(17/500), (483/1000), (487/1000), (467/1000), 244⟩
private theorem cell0_215Checked : cell0_215.checkAt 20000 ⟨(53869/2500), (2201/100), (9/40), (103/320)⟩ = true := by decide +kernel

private def cell0_211 : Tree := .x (53869/2500) cell0_212 cell0_215
private theorem cell0_211Checked : cell0_211.checkAt 20000 ⟨(4219/200), (2201/100), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_212Checked, cell0_215Checked⟩

private def cell0_216 : Tree := .leaf ⟨(17/500), (483/1000), (487/1000), (467/1000), 208⟩
private theorem cell0_216Checked : cell0_216.checkAt 20000 ⟨(4219/200), (2201/100), (103/320), (67/160)⟩ = true := by decide +kernel

private def cell0_210 : Tree := .i (103/320) cell0_211 cell0_216
private theorem cell0_210Checked : cell0_210.checkAt 20000 ⟨(4219/200), (2201/100), (9/40), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_211Checked, cell0_216Checked⟩

private def cell0_219 : Tree := .leaf ⟨(17/500), (483/1000), (487/1000), (467/1000), 246⟩
private theorem cell0_219Checked : cell0_219.checkAt 20000 ⟨(2201/100), (112411/5000), (9/40), (103/320)⟩ = true := by decide +kernel

private def cell0_220 : Tree := .leaf ⟨(17/500), (483/1000), (487/1000), (467/1000), 247⟩
private theorem cell0_220Checked : cell0_220.checkAt 20000 ⟨(112411/5000), (114823/5000), (9/40), (103/320)⟩ = true := by decide +kernel

private def cell0_218 : Tree := .x (112411/5000) cell0_219 cell0_220
private theorem cell0_218Checked : cell0_218.checkAt 20000 ⟨(2201/100), (114823/5000), (9/40), (103/320)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_219Checked, cell0_220Checked⟩

private def cell0_221 : Tree := .leaf ⟨(17/500), (483/1000), (487/1000), (467/1000), 219⟩
private theorem cell0_221Checked : cell0_221.checkAt 20000 ⟨(2201/100), (114823/5000), (103/320), (67/160)⟩ = true := by decide +kernel

private def cell0_217 : Tree := .i (103/320) cell0_218 cell0_221
private theorem cell0_217Checked : cell0_217.checkAt 20000 ⟨(2201/100), (114823/5000), (9/40), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_218Checked, cell0_221Checked⟩

private def cell0_209 : Tree := .x (2201/100) cell0_210 cell0_217
private theorem cell0_209Checked : cell0_209.checkAt 20000 ⟨(4219/200), (114823/5000), (9/40), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_210Checked, cell0_217Checked⟩

private def cell0_224 : Tree := .leaf ⟨(17/500), (483/1000), (487/1000), (467/1000), 183⟩
private theorem cell0_224Checked : cell0_224.checkAt 20000 ⟨(4219/200), (2201/100), (67/160), (33/64)⟩ = true := by decide +kernel

private def cell0_225 : Tree := .leaf ⟨(17/500), (483/1000), (487/1000), (467/1000), 171⟩
private theorem cell0_225Checked : cell0_225.checkAt 20000 ⟨(4219/200), (2201/100), (33/64), (49/80)⟩ = true := by decide +kernel

private def cell0_223 : Tree := .i (33/64) cell0_224 cell0_225
private theorem cell0_223Checked : cell0_223.checkAt 20000 ⟨(4219/200), (2201/100), (67/160), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_224Checked, cell0_225Checked⟩

private def cell0_226 : Tree := .leaf ⟨(17/500), (483/1000), (487/1000), (467/1000), 176⟩
private theorem cell0_226Checked : cell0_226.checkAt 20000 ⟨(2201/100), (114823/5000), (67/160), (49/80)⟩ = true := by decide +kernel

private def cell0_222 : Tree := .x (2201/100) cell0_223 cell0_226
private theorem cell0_222Checked : cell0_222.checkAt 20000 ⟨(4219/200), (114823/5000), (67/160), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_223Checked, cell0_226Checked⟩

private def cell0_208 : Tree := .i (67/160) cell0_209 cell0_222
private theorem cell0_208Checked : cell0_208.checkAt 20000 ⟨(4219/200), (114823/5000), (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_209Checked, cell0_222Checked⟩

private def cell0_230 : Tree := .leaf ⟨(7/200), (483/1000), (487/1000), (233/500), 249⟩
private theorem cell0_230Checked : cell0_230.checkAt 20000 ⟨(114823/5000), (239607/10000), (9/40), (103/320)⟩ = true := by decide +kernel

private def cell0_231 : Tree := .leaf ⟨(7/200), (483/1000), (487/1000), (233/500), 230⟩
private theorem cell0_231Checked : cell0_231.checkAt 20000 ⟨(114823/5000), (239607/10000), (103/320), (67/160)⟩ = true := by decide +kernel

private def cell0_229 : Tree := .i (103/320) cell0_230 cell0_231
private theorem cell0_229Checked : cell0_229.checkAt 20000 ⟨(114823/5000), (239607/10000), (9/40), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_230Checked, cell0_231Checked⟩

private def cell0_233 : Tree := .leaf ⟨(9/250), (241/500), (243/500), (93/200), 251⟩
private theorem cell0_233Checked : cell0_233.checkAt 20000 ⟨(239607/10000), 25, (9/40), (103/320)⟩ = true := by decide +kernel

private def cell0_234 : Tree := .leaf ⟨(9/250), (241/500), (243/500), (93/200), 237⟩
private theorem cell0_234Checked : cell0_234.checkAt 20000 ⟨(239607/10000), 25, (103/320), (67/160)⟩ = true := by decide +kernel

private def cell0_232 : Tree := .i (103/320) cell0_233 cell0_234
private theorem cell0_232Checked : cell0_232.checkAt 20000 ⟨(239607/10000), 25, (9/40), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_233Checked, cell0_234Checked⟩

private def cell0_228 : Tree := .x (239607/10000) cell0_229 cell0_232
private theorem cell0_228Checked : cell0_228.checkAt 20000 ⟨(114823/5000), 25, (9/40), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_229Checked, cell0_232Checked⟩

private def cell0_236 : Tree := .leaf ⟨(7/200), (483/1000), (487/1000), (233/500), 182⟩
private theorem cell0_236Checked : cell0_236.checkAt 20000 ⟨(114823/5000), (239607/10000), (67/160), (49/80)⟩ = true := by decide +kernel

private def cell0_237 : Tree := .leaf ⟨(9/250), (241/500), (243/500), (93/200), 187⟩
private theorem cell0_237Checked : cell0_237.checkAt 20000 ⟨(239607/10000), 25, (67/160), (49/80)⟩ = true := by decide +kernel

private def cell0_235 : Tree := .x (239607/10000) cell0_236 cell0_237
private theorem cell0_235Checked : cell0_235.checkAt 20000 ⟨(114823/5000), 25, (67/160), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_236Checked, cell0_237Checked⟩

private def cell0_227 : Tree := .i (67/160) cell0_228 cell0_235
private theorem cell0_227Checked : cell0_227.checkAt 20000 ⟨(114823/5000), 25, (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_228Checked, cell0_235Checked⟩

private def cell0_207 : Tree := .x (114823/5000) cell0_208 cell0_227
private theorem cell0_207Checked : cell0_207.checkAt 20000 ⟨(4219/200), 25, (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_208Checked, cell0_227Checked⟩

private def cell0_240 : Tree := .leaf ⟨(17/500), (483/1000), (487/1000), (467/1000), 149⟩
private theorem cell0_240Checked : cell0_240.checkAt 20000 ⟨(4219/200), (2201/100), (49/80), 1⟩ = true := by decide +kernel

private def cell0_241 : Tree := .leaf ⟨(17/500), (483/1000), (487/1000), (467/1000), 152⟩
private theorem cell0_241Checked : cell0_241.checkAt 20000 ⟨(2201/100), (114823/5000), (49/80), 1⟩ = true := by decide +kernel

private def cell0_239 : Tree := .x (2201/100) cell0_240 cell0_241
private theorem cell0_239Checked : cell0_239.checkAt 20000 ⟨(4219/200), (114823/5000), (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_240Checked, cell0_241Checked⟩

private def cell0_243 : Tree := .leaf ⟨(9/250), (241/500), (243/500), (93/200), 166⟩
private theorem cell0_243Checked : cell0_243.checkAt 20000 ⟨(114823/5000), 25, (49/80), (129/160)⟩ = true := by decide +kernel

private def cell0_244 : Tree := .leaf ⟨(9/250), (241/500), (243/500), (93/200), 157⟩
private theorem cell0_244Checked : cell0_244.checkAt 20000 ⟨(114823/5000), 25, (129/160), 1⟩ = true := by decide +kernel

private def cell0_242 : Tree := .i (129/160) cell0_243 cell0_244
private theorem cell0_242Checked : cell0_242.checkAt 20000 ⟨(114823/5000), 25, (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_243Checked, cell0_244Checked⟩

private def cell0_238 : Tree := .x (114823/5000) cell0_239 cell0_242
private theorem cell0_238Checked : cell0_238.checkAt 20000 ⟨(4219/200), 25, (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_239Checked, cell0_242Checked⟩

private def cell0_206 : Tree := .i (49/80) cell0_207 cell0_238
private theorem cell0_206Checked : cell0_206.checkAt 20000 ⟨(4219/200), 25, (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_207Checked, cell0_238Checked⟩

def tree0 : Tree := .x (4219/200) cell0_1 cell0_206
theorem tree0Checked : tree0.checkAt 20000 ⟨(89/5), 25, (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell0_1Checked, cell0_206Checked⟩

private def cell1_6 : Tree := .leaf ⟨(37/1000), (241/500), (243/500), (58/125), 252⟩
private theorem cell1_6Checked : cell1_6.checkAt 20000 ⟨25, (33141/1250), (9/40), (103/320)⟩ = true := by decide +kernel

private def cell1_7 : Tree := .leaf ⟨(37/1000), (241/500), (243/500), (58/125), 242⟩
private theorem cell1_7Checked : cell1_7.checkAt 20000 ⟨25, (33141/1250), (103/320), (67/160)⟩ = true := by decide +kernel

private def cell1_5 : Tree := .i (103/320) cell1_6 cell1_7
private theorem cell1_5Checked : cell1_5.checkAt 20000 ⟨25, (33141/1250), (9/40), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_6Checked, cell1_7Checked⟩

private def cell1_8 : Tree := .leaf ⟨(19/500), (481/1000), (243/500), (58/125), 247⟩
private theorem cell1_8Checked : cell1_8.checkAt 20000 ⟨(33141/1250), (281171/10000), (9/40), (67/160)⟩ = true := by decide +kernel

private def cell1_4 : Tree := .x (33141/1250) cell1_5 cell1_8
private theorem cell1_4Checked : cell1_4.checkAt 20000 ⟨25, (281171/10000), (9/40), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_5Checked, cell1_8Checked⟩

private def cell1_10 : Tree := .leaf ⟨(37/1000), (241/500), (243/500), (58/125), 194⟩
private theorem cell1_10Checked : cell1_10.checkAt 20000 ⟨25, (33141/1250), (67/160), (49/80)⟩ = true := by decide +kernel

private def cell1_11 : Tree := .leaf ⟨(19/500), (481/1000), (243/500), (58/125), 202⟩
private theorem cell1_11Checked : cell1_11.checkAt 20000 ⟨(33141/1250), (281171/10000), (67/160), (49/80)⟩ = true := by decide +kernel

private def cell1_9 : Tree := .x (33141/1250) cell1_10 cell1_11
private theorem cell1_9Checked : cell1_9.checkAt 20000 ⟨25, (281171/10000), (67/160), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_10Checked, cell1_11Checked⟩

private def cell1_3 : Tree := .i (67/160) cell1_4 cell1_9
private theorem cell1_3Checked : cell1_3.checkAt 20000 ⟨25, (281171/10000), (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_4Checked, cell1_9Checked⟩

private def cell1_14 : Tree := .leaf ⟨(39/1000), (481/1000), (97/200), (463/1000), 250⟩
private theorem cell1_14Checked : cell1_14.checkAt 20000 ⟨(281171/10000), (59637/2000), (9/40), (67/160)⟩ = true := by decide +kernel

private def cell1_15 : Tree := .leaf ⟨(1/25), (12/25), (97/200), (231/500), 252⟩
private theorem cell1_15Checked : cell1_15.checkAt 20000 ⟨(59637/2000), (79057/2500), (9/40), (67/160)⟩ = true := by decide +kernel

private def cell1_13 : Tree := .x (59637/2000) cell1_14 cell1_15
private theorem cell1_13Checked : cell1_13.checkAt 20000 ⟨(281171/10000), (79057/2500), (9/40), (67/160)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_14Checked, cell1_15Checked⟩

private def cell1_16 : Tree := .leaf ⟨(1/25), (12/25), (97/200), (231/500), 211⟩
private theorem cell1_16Checked : cell1_16.checkAt 20000 ⟨(281171/10000), (79057/2500), (67/160), (49/80)⟩ = true := by decide +kernel

private def cell1_12 : Tree := .i (67/160) cell1_13 cell1_16
private theorem cell1_12Checked : cell1_12.checkAt 20000 ⟨(281171/10000), (79057/2500), (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_13Checked, cell1_16Checked⟩

private def cell1_2 : Tree := .x (281171/10000) cell1_3 cell1_12
private theorem cell1_2Checked : cell1_2.checkAt 20000 ⟨25, (79057/2500), (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_3Checked, cell1_12Checked⟩

private def cell1_19 : Tree := .leaf ⟨(19/500), (481/1000), (243/500), (58/125), 175⟩
private theorem cell1_19Checked : cell1_19.checkAt 20000 ⟨25, (281171/10000), (49/80), (129/160)⟩ = true := by decide +kernel

private def cell1_20 : Tree := .leaf ⟨(19/500), (481/1000), (243/500), (58/125), 164⟩
private theorem cell1_20Checked : cell1_20.checkAt 20000 ⟨25, (281171/10000), (129/160), 1⟩ = true := by decide +kernel

private def cell1_18 : Tree := .i (129/160) cell1_19 cell1_20
private theorem cell1_18Checked : cell1_18.checkAt 20000 ⟨25, (281171/10000), (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_19Checked, cell1_20Checked⟩

private def cell1_22 : Tree := .leaf ⟨(1/25), (12/25), (97/200), (231/500), 184⟩
private theorem cell1_22Checked : cell1_22.checkAt 20000 ⟨(281171/10000), (79057/2500), (49/80), (129/160)⟩ = true := by decide +kernel

private def cell1_23 : Tree := .leaf ⟨(1/25), (12/25), (97/200), (231/500), 171⟩
private theorem cell1_23Checked : cell1_23.checkAt 20000 ⟨(281171/10000), (79057/2500), (129/160), 1⟩ = true := by decide +kernel

private def cell1_21 : Tree := .i (129/160) cell1_22 cell1_23
private theorem cell1_21Checked : cell1_21.checkAt 20000 ⟨(281171/10000), (79057/2500), (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_22Checked, cell1_23Checked⟩

private def cell1_17 : Tree := .x (281171/10000) cell1_18 cell1_21
private theorem cell1_17Checked : cell1_17.checkAt 20000 ⟨25, (79057/2500), (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_18Checked, cell1_21Checked⟩

private def cell1_1 : Tree := .i (49/80) cell1_2 cell1_17
private theorem cell1_1Checked : cell1_1.checkAt 20000 ⟨25, (79057/2500), (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_2Checked, cell1_17Checked⟩

private def cell1_27 : Tree := .leaf ⟨(43/1000), (479/1000), (121/250), (459/1000), 254⟩
private theorem cell1_27Checked : cell1_27.checkAt 20000 ⟨(79057/2500), (44457/1250), (9/40), (67/160)⟩ = true := by decide +kernel

private def cell1_28 : Tree := .leaf ⟨(43/1000), (479/1000), (121/250), (459/1000), 225⟩
private theorem cell1_28Checked : cell1_28.checkAt 20000 ⟨(79057/2500), (44457/1250), (67/160), (49/80)⟩ = true := by decide +kernel

private def cell1_26 : Tree := .i (67/160) cell1_27 cell1_28
private theorem cell1_26Checked : cell1_26.checkAt 20000 ⟨(79057/2500), (44457/1250), (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_27Checked, cell1_28Checked⟩

private def cell1_30 : Tree := .leaf ⟨(9/200), (239/500), (483/1000), (457/1000), 255⟩
private theorem cell1_30Checked : cell1_30.checkAt 20000 ⟨(44457/1250), 40, (9/40), (67/160)⟩ = true := by decide +kernel

private def cell1_31 : Tree := .leaf ⟨(9/200), (239/500), (483/1000), (457/1000), 237⟩
private theorem cell1_31Checked : cell1_31.checkAt 20000 ⟨(44457/1250), 40, (67/160), (49/80)⟩ = true := by decide +kernel

private def cell1_29 : Tree := .i (67/160) cell1_30 cell1_31
private theorem cell1_29Checked : cell1_29.checkAt 20000 ⟨(44457/1250), 40, (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_30Checked, cell1_31Checked⟩

private def cell1_25 : Tree := .x (44457/1250) cell1_26 cell1_29
private theorem cell1_25Checked : cell1_25.checkAt 20000 ⟨(79057/2500), 40, (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_26Checked, cell1_29Checked⟩

private def cell1_34 : Tree := .leaf ⟨(43/1000), (479/1000), (121/250), (459/1000), 193⟩
private theorem cell1_34Checked : cell1_34.checkAt 20000 ⟨(79057/2500), (44457/1250), (49/80), (129/160)⟩ = true := by decide +kernel

private def cell1_35 : Tree := .leaf ⟨(43/1000), (479/1000), (121/250), (459/1000), 178⟩
private theorem cell1_35Checked : cell1_35.checkAt 20000 ⟨(79057/2500), (44457/1250), (129/160), 1⟩ = true := by decide +kernel

private def cell1_33 : Tree := .i (129/160) cell1_34 cell1_35
private theorem cell1_33Checked : cell1_33.checkAt 20000 ⟨(79057/2500), (44457/1250), (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_34Checked, cell1_35Checked⟩

private def cell1_37 : Tree := .leaf ⟨(9/200), (239/500), (483/1000), (457/1000), 201⟩
private theorem cell1_37Checked : cell1_37.checkAt 20000 ⟨(44457/1250), 40, (49/80), (129/160)⟩ = true := by decide +kernel

private def cell1_38 : Tree := .leaf ⟨(9/200), (239/500), (483/1000), (457/1000), 184⟩
private theorem cell1_38Checked : cell1_38.checkAt 20000 ⟨(44457/1250), 40, (129/160), 1⟩ = true := by decide +kernel

private def cell1_36 : Tree := .i (129/160) cell1_37 cell1_38
private theorem cell1_36Checked : cell1_36.checkAt 20000 ⟨(44457/1250), 40, (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_37Checked, cell1_38Checked⟩

private def cell1_32 : Tree := .x (44457/1250) cell1_33 cell1_36
private theorem cell1_32Checked : cell1_32.checkAt 20000 ⟨(79057/2500), 40, (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_33Checked, cell1_36Checked⟩

private def cell1_24 : Tree := .i (49/80) cell1_25 cell1_32
private theorem cell1_24Checked : cell1_24.checkAt 20000 ⟨(79057/2500), 40, (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_25Checked, cell1_32Checked⟩

def tree1 : Tree := .x (79057/2500) cell1_1 cell1_24
theorem tree1Checked : tree1.checkAt 20000 ⟨25, 40, (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell1_1Checked, cell1_24Checked⟩

private def cell2_3 : Tree := .leaf ⟨(6/125), (477/1000), (241/500), (91/200), 246⟩
private theorem cell2_3Checked : cell2_3.checkAt 20000 ⟨40, (92013/2000), (9/40), (49/80)⟩ = true := by decide +kernel

private def cell2_4 : Tree := .leaf ⟨(13/250), (19/40), (12/25), (451/1000), 251⟩
private theorem cell2_4Checked : cell2_4.checkAt 20000 ⟨(92013/2000), (10583/200), (9/40), (49/80)⟩ = true := by decide +kernel

private def cell2_2 : Tree := .x (92013/2000) cell2_3 cell2_4
private theorem cell2_2Checked : cell2_2.checkAt 20000 ⟨40, (10583/200), (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell2_3Checked, cell2_4Checked⟩

private def cell2_7 : Tree := .leaf ⟨(6/125), (477/1000), (241/500), (91/200), 209⟩
private theorem cell2_7Checked : cell2_7.checkAt 20000 ⟨40, (92013/2000), (49/80), (129/160)⟩ = true := by decide +kernel

private def cell2_8 : Tree := .leaf ⟨(6/125), (477/1000), (241/500), (91/200), 192⟩
private theorem cell2_8Checked : cell2_8.checkAt 20000 ⟨40, (92013/2000), (129/160), 1⟩ = true := by decide +kernel

private def cell2_6 : Tree := .i (129/160) cell2_7 cell2_8
private theorem cell2_6Checked : cell2_6.checkAt 20000 ⟨40, (92013/2000), (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell2_7Checked, cell2_8Checked⟩

private def cell2_9 : Tree := .leaf ⟨(13/250), (19/40), (12/25), (451/1000), 194⟩
private theorem cell2_9Checked : cell2_9.checkAt 20000 ⟨(92013/2000), (10583/200), (49/80), 1⟩ = true := by decide +kernel

private def cell2_5 : Tree := .x (92013/2000) cell2_6 cell2_9
private theorem cell2_5Checked : cell2_5.checkAt 20000 ⟨40, (10583/200), (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell2_6Checked, cell2_9Checked⟩

private def cell2_1 : Tree := .i (49/80) cell2_2 cell2_5
private theorem cell2_1Checked : cell2_1.checkAt 20000 ⟨40, (10583/200), (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell2_2Checked, cell2_5Checked⟩

private def cell2_12 : Tree := .leaf ⟨(7/125), (473/1000), (239/500), (56/125), 254⟩
private theorem cell2_12Checked : cell2_12.checkAt 20000 ⟨(10583/200), (608609/10000), (9/40), (49/80)⟩ = true := by decide +kernel

private def cell2_13 : Tree := .leaf ⟨(3/50), (471/1000), (119/250), (111/250), 255⟩
private theorem cell2_13Checked : cell2_13.checkAt 20000 ⟨(608609/10000), 70, (9/40), (49/80)⟩ = true := by decide +kernel

private def cell2_11 : Tree := .x (608609/10000) cell2_12 cell2_13
private theorem cell2_11Checked : cell2_11.checkAt 20000 ⟨(10583/200), 70, (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell2_12Checked, cell2_13Checked⟩

private def cell2_15 : Tree := .leaf ⟨(3/50), (471/1000), (119/250), (111/250), 224⟩
private theorem cell2_15Checked : cell2_15.checkAt 20000 ⟨(10583/200), 70, (49/80), (129/160)⟩ = true := by decide +kernel

private def cell2_16 : Tree := .leaf ⟨(3/50), (471/1000), (119/250), (111/250), 207⟩
private theorem cell2_16Checked : cell2_16.checkAt 20000 ⟨(10583/200), 70, (129/160), 1⟩ = true := by decide +kernel

private def cell2_14 : Tree := .i (129/160) cell2_15 cell2_16
private theorem cell2_14Checked : cell2_14.checkAt 20000 ⟨(10583/200), 70, (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell2_15Checked, cell2_16Checked⟩

private def cell2_10 : Tree := .i (49/80) cell2_11 cell2_14
private theorem cell2_10Checked : cell2_10.checkAt 20000 ⟨(10583/200), 70, (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell2_11Checked, cell2_14Checked⟩

def tree2 : Tree := .x (10583/200) cell2_1 cell2_10
theorem tree2Checked : tree2.checkAt 20000 ⟨40, 70, (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell2_1Checked, cell2_10Checked⟩

private def cell3_3 : Tree := .leaf ⟨(33/500), (469/1000), (237/500), (11/25), 256⟩
private theorem cell3_3Checked : cell3_3.checkAt 20000 ⟨70, (52933/625), (9/40), (49/80)⟩ = true := by decide +kernel

private def cell3_4 : Tree := .leaf ⟨(9/125), (233/500), (471/1000), (87/200), 256⟩
private theorem cell3_4Checked : cell3_4.checkAt 20000 ⟨(52933/625), (204939/2000), (9/40), (49/80)⟩ = true := by decide +kernel

private def cell3_2 : Tree := .x (52933/625) cell3_3 cell3_4
private theorem cell3_2Checked : cell3_2.checkAt 20000 ⟨70, (204939/2000), (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell3_3Checked, cell3_4Checked⟩

private def cell3_5 : Tree := .leaf ⟨(87/1000), (459/1000), (58/125), (423/1000), 256⟩
private theorem cell3_5Checked : cell3_5.checkAt 20000 ⟨(204939/2000), 150, (9/40), (49/80)⟩ = true := by decide +kernel

private def cell3_1 : Tree := .x (204939/2000) cell3_2 cell3_5
private theorem cell3_1Checked : cell3_1.checkAt 20000 ⟨70, 150, (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell3_2Checked, cell3_5Checked⟩

private def cell3_8 : Tree := .leaf ⟨(9/125), (233/500), (471/1000), (87/200), 233⟩
private theorem cell3_8Checked : cell3_8.checkAt 20000 ⟨70, (204939/2000), (49/80), (129/160)⟩ = true := by decide +kernel

private def cell3_9 : Tree := .leaf ⟨(9/125), (233/500), (471/1000), (87/200), 219⟩
private theorem cell3_9Checked : cell3_9.checkAt 20000 ⟨70, (204939/2000), (129/160), 1⟩ = true := by decide +kernel

private def cell3_7 : Tree := .i (129/160) cell3_8 cell3_9
private theorem cell3_7Checked : cell3_7.checkAt 20000 ⟨70, (204939/2000), (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell3_8Checked, cell3_9Checked⟩

private def cell3_11 : Tree := .leaf ⟨(87/1000), (459/1000), (58/125), (423/1000), 240⟩
private theorem cell3_11Checked : cell3_11.checkAt 20000 ⟨(204939/2000), 150, (49/80), (129/160)⟩ = true := by decide +kernel

private def cell3_12 : Tree := .leaf ⟨(87/1000), (459/1000), (58/125), (423/1000), 229⟩
private theorem cell3_12Checked : cell3_12.checkAt 20000 ⟨(204939/2000), 150, (129/160), 1⟩ = true := by decide +kernel

private def cell3_10 : Tree := .i (129/160) cell3_11 cell3_12
private theorem cell3_10Checked : cell3_10.checkAt 20000 ⟨(204939/2000), 150, (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell3_11Checked, cell3_12Checked⟩

private def cell3_6 : Tree := .x (204939/2000) cell3_7 cell3_10
private theorem cell3_6Checked : cell3_6.checkAt 20000 ⟨70, 150, (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell3_7Checked, cell3_10Checked⟩

def tree3 : Tree := .i (49/80) cell3_1 cell3_6
theorem tree3Checked : tree3.checkAt 20000 ⟨70, 150, (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell3_1Checked, cell3_6Checked⟩

private def cell4_2 : Tree := .leaf ⟨(1/10), (227/500), (457/1000), (413/1000), 256⟩
private theorem cell4_2Checked : cell4_2.checkAt 20000 ⟨150, (53033/250), (9/40), (49/80)⟩ = true := by decide +kernel

private def cell4_3 : Tree := .leaf ⟨(1/10), (227/500), (457/1000), (413/1000), 256⟩
private theorem cell4_3Checked : cell4_3.checkAt 20000 ⟨(53033/250), 300, (9/40), (49/80)⟩ = true := by decide +kernel

private def cell4_1 : Tree := .x (53033/250) cell4_2 cell4_3
private theorem cell4_1Checked : cell4_1.checkAt 20000 ⟨150, 300, (9/40), (49/80)⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell4_2Checked, cell4_3Checked⟩

private def cell4_5 : Tree := .leaf ⟨(1/10), (227/500), (457/1000), (413/1000), 244⟩
private theorem cell4_5Checked : cell4_5.checkAt 20000 ⟨150, 300, (49/80), (129/160)⟩ = true := by decide +kernel

private def cell4_7 : Tree := .leaf ⟨(1/10), (227/500), (457/1000), (413/1000), 236⟩
private theorem cell4_7Checked : cell4_7.checkAt 20000 ⟨150, (53033/250), (129/160), 1⟩ = true := by decide +kernel

private def cell4_8 : Tree := .leaf ⟨(1/10), (227/500), (457/1000), (413/1000), 241⟩
private theorem cell4_8Checked : cell4_8.checkAt 20000 ⟨(53033/250), 300, (129/160), 1⟩ = true := by decide +kernel

private def cell4_6 : Tree := .x (53033/250) cell4_7 cell4_8
private theorem cell4_6Checked : cell4_6.checkAt 20000 ⟨150, 300, (129/160), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell4_7Checked, cell4_8Checked⟩

private def cell4_4 : Tree := .i (129/160) cell4_5 cell4_6
private theorem cell4_4Checked : cell4_4.checkAt 20000 ⟨150, 300, (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell4_5Checked, cell4_6Checked⟩

def tree4 : Tree := .i (49/80) cell4_1 cell4_4
theorem tree4Checked : tree4.checkAt 20000 ⟨150, 300, (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell4_1Checked, cell4_4Checked⟩

private def cell5_1 : Tree := .leaf ⟨(1/10), (227/500), (457/1000), (413/1000), 256⟩
private theorem cell5_1Checked : cell5_1.checkAt 20000 ⟨300, 700, (9/40), (49/80)⟩ = true := by decide +kernel

private def cell5_3 : Tree := .leaf ⟨(1/10), (227/500), (457/1000), (413/1000), 251⟩
private theorem cell5_3Checked : cell5_3.checkAt 20000 ⟨300, 700, (49/80), (129/160)⟩ = true := by decide +kernel

private def cell5_4 : Tree := .leaf ⟨(1/10), (227/500), (457/1000), (413/1000), 245⟩
private theorem cell5_4Checked : cell5_4.checkAt 20000 ⟨300, 700, (129/160), 1⟩ = true := by decide +kernel

private def cell5_2 : Tree := .i (129/160) cell5_3 cell5_4
private theorem cell5_2Checked : cell5_2.checkAt 20000 ⟨300, 700, (49/80), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell5_3Checked, cell5_4Checked⟩

def tree5 : Tree := .i (49/80) cell5_1 cell5_2
theorem tree5Checked : tree5.checkAt 20000 ⟨300, 700, (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell5_1Checked, cell5_2Checked⟩

private def cell6_1 : Tree := .leaf ⟨(1/10), (227/500), (457/1000), (413/1000), 256⟩
private theorem cell6_1Checked : cell6_1.checkAt 20000 ⟨700, 1500, (9/40), (49/80)⟩ = true := by decide +kernel

private def cell6_2 : Tree := .leaf ⟨(1/10), (227/500), (457/1000), (413/1000), 249⟩
private theorem cell6_2Checked : cell6_2.checkAt 20000 ⟨700, 1500, (49/80), 1⟩ = true := by decide +kernel

def tree6 : Tree := .i (49/80) cell6_1 cell6_2
theorem tree6Checked : tree6.checkAt 20000 ⟨700, 1500, (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell6_1Checked, cell6_2Checked⟩

private def cell7_1 : Tree := .leaf ⟨(1/10), (227/500), (457/1000), (413/1000), 256⟩
private theorem cell7_1Checked : cell7_1.checkAt 20000 ⟨1500, 4000, (9/40), (49/80)⟩ = true := by decide +kernel

private def cell7_2 : Tree := .leaf ⟨(1/10), (227/500), (457/1000), (413/1000), 252⟩
private theorem cell7_2Checked : cell7_2.checkAt 20000 ⟨1500, 4000, (49/80), 1⟩ = true := by decide +kernel

def tree7 : Tree := .i (49/80) cell7_1 cell7_2
theorem tree7Checked : tree7.checkAt 20000 ⟨1500, 4000, (9/40), 1⟩ = true := Bool.and_eq_true_iff.mpr ⟨cell7_1Checked, cell7_2Checked⟩

end Borcea.TenthCells.TwentyThousand

