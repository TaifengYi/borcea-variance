import Borcea.OrdinaryCache
import Borcea.CachedTailOrdinary12

namespace Borcea.LowDegreeCover.CachedMiddleOrdinary12
open FiniteCells FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

private def p525 : TraceProfile := ⟨⟨11,7,(38837/65536),(17019/65536),(1387/8192),(5955403655/10000000000),⟨(35/16),(71/32)⟩⟩,0,12,10⟩
private theorem valid525 : (CachedTailOrdinary12.table.getRow 525).map (fun r => r.p) = some p525 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p528 : TraceProfile := ⟨⟨11,7,(38837/65536),(4235/16384),(10975/65536),(6037458585/10000000000),⟨(141/64),(143/64)⟩⟩,0,12,10⟩
private theorem valid528 : (CachedTailOrdinary12.table.getRow 528).map (fun r => r.p) = some p528 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p531 : TraceProfile := ⟨⟨11,7,(38837/65536),(16627/65536),(5255/32768),(6359891708/10000000000),⟨(145/64),(147/64)⟩⟩,0,12,10⟩
private theorem valid531 : (CachedTailOrdinary12.table.getRow 531).map (fun r => r.p) = some p531 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p534 : TraceProfile := ⟨⟨11,7,(38837/65536),(8275/32768),(10397/65536),(6439118469/10000000000),⟨(73/32),(37/16)⟩⟩,0,12,10⟩
private theorem valid534 : (CachedTailOrdinary12.table.getRow 534).map (fun r => r.p) = some p534 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p579 : TraceProfile := ⟨⟨41,25,(55481/65536),(15541/65536),(1059/8192),(5534436463/10000000000),⟨(285/128),(287/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid579 : (CachedTailOrdinary12.table.getRow 579).map (fun r => r.p) = some p579 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p592 : TraceProfile := ⟨⟨41,25,(55481/65536),(19085/65536),(2553/16384),(5284413918/10000000000),⟨(291/128),(293/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid592 : (CachedTailOrdinary12.table.getRow 592).map (fun r => r.p) = some p592 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p599 : TraceProfile := ⟨⟨41,25,(55481/65536),(18997/65536),(10105/65536),(5370455498/10000000000),⟨(293/128),(295/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid599 : (CachedTailOrdinary12.table.getRow 599).map (fun r => r.p) = some p599 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p603 : TraceProfile := ⟨⟨41,25,(55481/65536),(18909/65536),(9999/65536),(5455915438/10000000000),⟨(295/128),(297/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid603 : (CachedTailOrdinary12.table.getRow 603).map (fun r => r.p) = some p603 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p644 : TraceProfile := ⟨⟨11,7,(22235/65536),(5259/16384),(16615/65536),(2686226598/10000000000),⟨(93/64),(95/64)⟩⟩,0,12,10⟩
private theorem valid644 : (CachedTailOrdinary12.table.getRow 644).map (fun r => r.p) = some p644 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p649 : TraceProfile := ⟨⟨11,7,(12241/32768),(5057/16384),(14733/65536),(3566951312/10000000000),⟨(51/32),(105/64)⟩⟩,0,12,10⟩
private theorem valid649 : (CachedTailOrdinary12.table.getRow 649).map (fun r => r.p) = some p649 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p823 : TraceProfile := ⟨⟨41,25,(26921/32768),(17347/65536),(13703/65536),(3230247234/10000000000),⟨(119/64),(15/8)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid823 : (CachedTailOrdinary12.table.getRow 823).map (fun r => r.p) = some p823 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p837 : TraceProfile := ⟨⟨41,25,(55481/65536),(20665/65536),(14927/65536),(3633062508/10000000000),⟨(257/128),(259/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid837 : (CachedTailOrdinary12.table.getRow 837).map (fun r => r.p) = some p837 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p847 : TraceProfile := ⟨⟨41,25,(27259/32768),(17227/65536),(13467/65536),(3345292880/10000000000),⟨(241/128),(243/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid847 : (CachedTailOrdinary12.table.getRow 847).map (fun r => r.p) = some p847 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p849 : TraceProfile := ⟨⟨11,7,(18289/32768),(9323/32768),(13851/65536),(4328179944/10000000000),⟨(121/64),(61/32)⟩⟩,0,12,10⟩
private theorem valid849 : (CachedTailOrdinary12.table.getRow 849).map (fun r => r.p) = some p849 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p855 : TraceProfile := ⟨⟨41,25,(13573/16384),(17267/65536),(13545/65536),(3307120736/10000000000),⟨(15/8),(121/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid855 : (CachedTailOrdinary12.table.getRow 855).map (fun r => r.p) = some p855 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p858 : TraceProfile := ⟨⟨41,25,(6871/8192),(17147/65536),(13313/65536),(3421349473/10000000000),⟨(243/128),(245/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid858 : (CachedTailOrdinary12.table.getRow 858).map (fun r => r.p) = some p858 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p862 : TraceProfile := ⟨⟨41,25,(54743/65536),(17187/65536),(13389/65536),(3383432003/10000000000),⟨(121/64),(61/32)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid862 : (CachedTailOrdinary12.table.getRow 862).map (fun r => r.p) = some p862 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p866 : TraceProfile := ⟨⟨41,25,(55419/65536),(17067/65536),(1645/8192),(3496988538/10000000000),⟨(245/128),(247/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid866 : (CachedTailOrdinary12.table.getRow 866).map (fun r => r.p) = some p866 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p868 : TraceProfile := ⟨⟨11,7,(9295/16384),(18473/65536),(13529/65536),(4479235790/10000000000),⟨(123/64),(31/16)⟩⟩,0,12,10⟩
private theorem valid868 : (CachedTailOrdinary12.table.getRow 868).map (fun r => r.p) = some p868 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p873 : TraceProfile := ⟨⟨41,25,(55481/65536),(17027/65536),(13085/65536),(3544112931/10000000000),⟨(123/64),(31/16)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid873 : (CachedTailOrdinary12.table.getRow 873).map (fun r => r.p) = some p873 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p877 : TraceProfile := ⟨⟨41,25,(55481/65536),(16987/65536),(6505/32768),(3594695854/10000000000),⟨(247/128),(249/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid877 : (CachedTailOrdinary12.table.getRow 877).map (fun r => r.p) = some p877 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p883 : TraceProfile := ⟨⟨41,25,(55481/65536),(4237/16384),(1617/8192),(3644944115/10000000000),⟨(31/16),(125/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid883 : (CachedTailOrdinary12.table.getRow 883).map (fun r => r.p) = some p883 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p900 : TraceProfile := ⟨⟨11,7,(37783/65536),(18301/65536),(13217/65536),(4628202695/10000000000),⟨(125/64),(63/32)⟩⟩,0,12,10⟩
private theorem valid900 : (CachedTailOrdinary12.table.getRow 900).map (fun r => r.p) = some p900 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p905 : TraceProfile := ⟨⟨41,25,(55481/65536),(20957/65536),(7721/32768),(3327444949/10000000000),⟨(251/128),(253/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid905 : (CachedTailOrdinary12.table.getRow 905).map (fun r => r.p) = some p905 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p908 : TraceProfile := ⟨⟨41,25,(55481/65536),(10503/32768),(7765/32768),(3275744113/10000000000),⟨(125/64),(63/32)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid908 : (CachedTailOrdinary12.table.getRow 908).map (fun r => r.p) = some p908 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p910 : TraceProfile := ⟨⟨11,7,(9521/16384),(2277/8192),(13065/65536),(4701901290/10000000000),⟨(63/32),(127/64)⟩⟩,0,12,10⟩
private theorem valid910 : (CachedTailOrdinary12.table.getRow 910).map (fun r => r.p) = some p910 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p915 : TraceProfile := ⟨⟨41,25,(55481/65536),(20859/65536),(3817/16384),(3430189992/10000000000),⟨(253/128),(255/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid915 : (CachedTailOrdinary12.table.getRow 915).map (fun r => r.p) = some p915 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p918 : TraceProfile := ⟨⟨41,25,(55481/65536),(5227/16384),(15355/65536),(3378918333/10000000000),⟨(63/32),(127/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid918 : (CachedTailOrdinary12.table.getRow 918).map (fun r => r.p) = some p918 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p924 : TraceProfile := ⟨⟨41,25,(55481/65536),(10381/32768),(1887/8192),(3532033761/10000000000),⟨(255/128),(257/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid924 : (CachedTailOrdinary12.table.getRow 924).map (fun r => r.p) = some p924 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p930 : TraceProfile := ⟨⟨41,25,(55481/65536),(20713/65536),(3753/16384),(3582668786/10000000000),⟨2,(129/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid930 : (CachedTailOrdinary12.table.getRow 930).map (fun r => r.p) = some p930 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p996 : TraceProfile := ⟨⟨11,7,(38837/65536),(17793/65536),(12337/65536),(5107957875/10000000000),⟨(131/64),(33/16)⟩⟩,0,12,10⟩
private theorem valid996 : (CachedTailOrdinary12.table.getRow 996).map (fun r => r.p) = some p996 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1005 : TraceProfile := ⟨⟨41,25,(55481/65536),(2559/8192),(3649/16384),(3832564200/10000000000),⟨(261/128),(263/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1005 : (CachedTailOrdinary12.table.getRow 1005).map (fun r => r.p) = some p1005 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1014 : TraceProfile := ⟨⟨41,25,(55481/65536),(20281/65536),(14275/65536),(4028709484/10000000000),⟨(265/128),(267/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1014 : (CachedTailOrdinary12.table.getRow 1014).map (fun r => r.p) = some p1014 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1021 : TraceProfile := ⟨⟨41,25,(55481/65536),(10093/32768),(7059/32768),(4125605033/10000000000),⟨(267/128),(269/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1021 : (CachedTailOrdinary12.table.getRow 1021).map (fun r => r.p) = some p1021 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1029 : TraceProfile := ⟨⟨41,25,(55481/65536),(20233/65536),(3549/16384),(4077292088/10000000000),⟨(133/64),(67/32)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1029 : (CachedTailOrdinary12.table.getRow 1029).map (fun r => r.p) = some p1029 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1034 : TraceProfile := ⟨⟨41,25,(55481/65536),(10069/32768),(1755/8192),(4173801554/10000000000),⟨(67/32),(135/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1034 : (CachedTailOrdinary12.table.getRow 1034).map (fun r => r.p) = some p1034 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1038 : TraceProfile := ⟨⟨41,25,(55481/65536),(2565/8192),(7339/32768),(3783009852/10000000000),⟨(65/32),(131/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1038 : (CachedTailOrdinary12.table.getRow 1038).map (fun r => r.p) = some p1038 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1041 : TraceProfile := ⟨⟨41,25,(55481/65536),(2553/8192),(14515/65536),(3881907070/10000000000),⟨(131/64),(33/16)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1041 : (CachedTailOrdinary12.table.getRow 1041).map (fun r => r.p) = some p1041 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1052 : TraceProfile := ⟨⟨41,25,(55481/65536),(311/1024),(3415/16384),(4411505268/10000000000),⟨(273/128),(275/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1052 : (CachedTailOrdinary12.table.getRow 1052).map (fun r => r.p) = some p1052 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1061 : TraceProfile := ⟨⟨41,25,(55481/65536),(9975/32768),(13735/65536),(4364390204/10000000000),⟨(17/8),(137/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1061 : (CachedTailOrdinary12.table.getRow 1061).map (fun r => r.p) = some p1061 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1065 : TraceProfile := ⟨⟨41,25,(55481/65536),(15909/65536),(4471/32768),(5129064126/10000000000),⟨(275/128),(277/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1065 : (CachedTailOrdinary12.table.getRow 1065).map (fun r => r.p) = some p1065 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1072 : TraceProfile := ⟨⟨41,25,(55481/65536),(7917/32768),(8845/65536),(5188563073/10000000000),⟨(277/128),(279/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1072 : (CachedTailOrdinary12.table.getRow 1072).map (fun r => r.p) = some p1072 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1078 : TraceProfile := ⟨⟨41,25,(55481/65536),(15797/65536),(8797/65536),(5232374732/10000000000),⟨(139/64),(35/16)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1078 : (CachedTailOrdinary12.table.getRow 1078).map (fun r => r.p) = some p1078 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1081 : TraceProfile := ⟨⟨41,25,(55481/65536),(15871/65536),(8893/65536),(5144632532/10000000000),⟨(69/32),(139/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1081 : (CachedTailOrdinary12.table.getRow 1081).map (fun r => r.p) = some p1081 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1173 : TraceProfile := ⟨⟨41,25,(55481/65536),(15687/65536),(541/4096),(5362703534/10000000000),⟨(281/128),(283/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1173 : (CachedTailOrdinary12.table.getRow 1173).map (fun r => r.p) = some p1173 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1176 : TraceProfile := ⟨⟨41,25,(55481/65536),(7807/32768),(8563/65536),(5448880496/10000000000),⟨(283/128),(285/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1176 : (CachedTailOrdinary12.table.getRow 1176).map (fun r => r.p) = some p1176 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1180 : TraceProfile := ⟨⟨41,25,(55481/65536),(301/1024),(10431/65536),(5223262198/10000000000),⟨(287/128),(289/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1180 : (CachedTailOrdinary12.table.getRow 1180).map (fun r => r.p) = some p1180 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1186 : TraceProfile := ⟨⟨41,25,(55481/65536),(19219/65536),(1297/8192),(5229659061/10000000000),⟨(9/4),(145/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1186 : (CachedTailOrdinary12.table.getRow 1186).map (fun r => r.p) = some p1186 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1189 : TraceProfile := ⟨⟨41,25,(55481/65536),(4827/16384),(10487/65536),(5211535041/10000000000),⟨(143/64),(9/4)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1189 : (CachedTailOrdinary12.table.getRow 1189).map (fun r => r.p) = some p1189 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1192 : TraceProfile := ⟨⟨41,25,(55481/65536),(3931/16384),(8703/65536),(5319336445/10000000000),⟨(35/16),(141/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1192 : (CachedTailOrdinary12.table.getRow 1192).map (fun r => r.p) = some p1192 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1195 : TraceProfile := ⟨⟨41,25,(55481/65536),(7825/32768),(8609/65536),(5405954791/10000000000),⟨(141/64),(71/32)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1195 : (CachedTailOrdinary12.table.getRow 1195).map (fun r => r.p) = some p1195 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1205 : TraceProfile := ⟨⟨41,25,(55481/65536),(9565/32768),(5133/32768),(5245740714/10000000000),⟨(145/64),(73/32)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1205 : (CachedTailOrdinary12.table.getRow 1205).map (fun r => r.p) = some p1205 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1208 : TraceProfile := ⟨⟨41,25,(55481/65536),(19041/65536),(5079/32768),(5327521002/10000000000),⟨(73/32),(147/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1208 : (CachedTailOrdinary12.table.getRow 1208).map (fun r => r.p) = some p1208 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1211 : TraceProfile := ⟨⟨41,25,(55481/65536),(9433/32768),(9947/65536),(5498328059/10000000000),⟨(37/16),(149/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1211 : (CachedTailOrdinary12.table.getRow 1211).map (fun r => r.p) = some p1211 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1215 : TraceProfile := ⟨⟨41,25,(55481/65536),(9411/32768),(9895/65536),(5540686668/10000000000),⟨(297/128),(299/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1215 : (CachedTailOrdinary12.table.getRow 1215).map (fun r => r.p) = some p1215 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1276 : TraceProfile := ⟨⟨11,7,(6247/16384),(21867/65536),(9577/32768),(1398398976/10000000000),⟨(41/32),(21/16)⟩⟩,0,12,10⟩
private theorem valid1276 : (CachedTailOrdinary12.table.getRow 1276).map (fun r => r.p) = some p1276 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1316 : TraceProfile := ⟨⟨11,7,(9935/32768),(21799/65536),(9453/32768),(1741664189/10000000000),⟨(83/64),(85/64)⟩⟩,0,12,10⟩
private theorem valid1316 : (CachedTailOrdinary12.table.getRow 1316).map (fun r => r.p) = some p1316 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1323 : TraceProfile := ⟨⟨11,7,(20461/65536),(21621/65536),(9151/32768),(1935093067/10000000000),⟨(43/32),(87/64)⟩⟩,0,12,10⟩
private theorem valid1323 : (CachedTailOrdinary12.table.getRow 1323).map (fun r => r.p) = some p1323 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1332 : TraceProfile := ⟨⟨11,7,(21171/65536),(21395/65536),(17605/65536),(2221510306/10000000000),⟨(89/64),(45/32)⟩⟩,0,12,10⟩
private theorem valid1332 : (CachedTailOrdinary12.table.getRow 1332).map (fun r => r.p) = some p1332 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1410 : TraceProfile := ⟨⟨11,7,(19633/65536),(21867/65536),(9577/32768),(1643576368/10000000000),⟨(41/32),(21/16)⟩⟩,0,12,10⟩
private theorem valid1410 : (CachedTailOrdinary12.table.getRow 1410).map (fun r => r.p) = some p1410 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1412 : TraceProfile := ⟨⟨41,25,(13625/32768),(20093/65536),(16967/65536),(1201848692/10000000000),⟨(167/128),(169/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1412 : (CachedTailOrdinary12.table.getRow 1412).map (fun r => r.p) = some p1412 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1438 : TraceProfile := ⟨⟨41,25,(28547/65536),(19827/65536),(2017/8192),(1593022366/10000000000),⟨(175/128),(177/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid1438 : (CachedTailOrdinary12.table.getRow 1438).map (fun r => r.p) = some p1438 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1475 : TraceProfile := ⟨⟨11,7,(22117/65536),(21077/65536),(8361/32768),(2594140769/10000000000),⟨(93/64),(47/32)⟩⟩,0,12,10⟩
private theorem valid1475 : (CachedTailOrdinary12.table.getRow 1475).map (fun r => r.p) = some p1475 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1476 : TraceProfile := ⟨⟨11,7,(22353/65536),(20995/65536),(16509/65536),(2685722070/10000000000),⟨(47/32),(95/64)⟩⟩,0,12,10⟩
private theorem valid1476 : (CachedTailOrdinary12.table.getRow 1476).map (fun r => r.p) = some p1476 :=
  OrdinaryCache.profile_eq (by decide +kernel)

def treePart01 : OrdinaryCache.Index CachedTailOrdinary12.table.getRow := (.join 1014 (.join 862 (.join 644 (.join 579 (.join 531 (.join 528 (.one 525 p525 valid525) (.one 528 p528 valid528)) (.join 534 (.one 531 p531 valid531) (.one 534 p534 valid534))) (.join 599 (.join 592 (.one 579 p579 valid579) (.one 592 p592 valid592)) (.join 603 (.one 599 p599 valid599) (.one 603 p603 valid603)))) (.join 847 (.join 823 (.join 649 (.one 644 p644 valid644) (.one 649 p649 valid649)) (.join 837 (.one 823 p823 valid823) (.one 837 p837 valid837))) (.join 855 (.join 849 (.one 847 p847 valid847) (.one 849 p849 valid849)) (.join 858 (.one 855 p855 valid855) (.one 858 p858 valid858))))) (.join 908 (.join 877 (.join 868 (.join 866 (.one 862 p862 valid862) (.one 866 p866 valid866)) (.join 873 (.one 868 p868 valid868) (.one 873 p873 valid873))) (.join 900 (.join 883 (.one 877 p877 valid877) (.one 883 p883 valid883)) (.join 905 (.one 900 p900 valid900) (.one 905 p905 valid905)))) (.join 924 (.join 915 (.join 910 (.one 908 p908 valid908) (.one 910 p910 valid910)) (.join 918 (.one 915 p915 valid915) (.one 918 p918 valid918))) (.join 996 (.join 930 (.one 924 p924 valid924) (.one 930 p930 valid930)) (.join 1005 (.one 996 p996 valid996) (.one 1005 p1005 valid1005)))))) (.join 1189 (.join 1065 (.join 1038 (.join 1029 (.join 1021 (.one 1014 p1014 valid1014) (.one 1021 p1021 valid1021)) (.join 1034 (.one 1029 p1029 valid1029) (.one 1034 p1034 valid1034))) (.join 1052 (.join 1041 (.one 1038 p1038 valid1038) (.one 1041 p1041 valid1041)) (.join 1061 (.one 1052 p1052 valid1052) (.one 1061 p1061 valid1061)))) (.join 1173 (.join 1078 (.join 1072 (.one 1065 p1065 valid1065) (.one 1072 p1072 valid1072)) (.join 1081 (.one 1078 p1078 valid1078) (.one 1081 p1081 valid1081))) (.join 1180 (.join 1176 (.one 1173 p1173 valid1173) (.one 1176 p1176 valid1176)) (.join 1186 (.one 1180 p1180 valid1180) (.one 1186 p1186 valid1186))))) (.join 1316 (.join 1208 (.join 1195 (.join 1192 (.one 1189 p1189 valid1189) (.one 1192 p1192 valid1192)) (.join 1205 (.one 1195 p1195 valid1195) (.one 1205 p1205 valid1205))) (.join 1215 (.join 1211 (.one 1208 p1208 valid1208) (.one 1211 p1211 valid1211)) (.join 1276 (.one 1215 p1215 valid1215) (.one 1276 p1276 valid1276)))) (.join 1412 (.join 1332 (.join 1323 (.one 1316 p1316 valid1316) (.one 1323 p1323 valid1323)) (.join 1410 (.one 1332 p1332 valid1332) (.one 1410 p1410 valid1410))) (.join 1475 (.join 1438 (.one 1412 p1412 valid1412) (.one 1438 p1438 valid1438)) (.join 1476 (.one 1475 p1475 valid1475) (.one 1476 p1476 valid1476)))))))

end Borcea.LowDegreeCover.CachedMiddleOrdinary12
