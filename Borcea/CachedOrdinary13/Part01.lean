import Borcea.OrdinaryCache
import Borcea.DeferredOrdinary13

namespace Borcea.LowDegreeCover.CachedOrdinary13
open FiniteCells FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

private def p987 : TraceProfile := ⟨⟨11,7,(24719/65536),(5035/16384),(7275/32768),(3566562971/10000000000),⟨(13/8),(105/64)⟩⟩,0,13,11⟩
private theorem valid987 : (DeferredOrdinary13.table.getRow 987).map (fun r => r.p) = some p987 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p991 : TraceProfile := ⟨⟨41,25,(11771/16384),(4641/16384),(16377/65536),(2033663805/10000000000),⟨(13/8),(105/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid991 : (DeferredOrdinary13.table.getRow 991).map (fun r => r.p) = some p991 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p994 : TraceProfile := ⟨⟨11,7,(12537/32768),(20009/65536),(14281/65536),(3735571389/10000000000),⟨(105/64),(107/64)⟩⟩,0,13,11⟩
private theorem valid994 : (DeferredOrdinary13.table.getRow 994).map (fun r => r.p) = some p994 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p995 : TraceProfile := ⟨⟨11,7,(12655/32768),(19921/65536),(7053/32768),(3819105325/10000000000),⟨(53/32),(27/16)⟩⟩,0,13,11⟩
private theorem valid995 : (DeferredOrdinary13.table.getRow 995).map (fun r => r.p) = some p995 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p996 : TraceProfile := ⟨⟨11,7,(25547/65536),(2479/8192),(3483/16384),(3902143948/10000000000),⟨(107/64),(109/64)⟩⟩,0,13,11⟩
private theorem valid996 : (DeferredOrdinary13.table.getRow 996).map (fun r => r.p) = some p996 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p997 : TraceProfile := ⟨⟨11,7,(25783/65536),(617/2048),(6881/32768),(3984518997/10000000000),⟨(27/16),(55/32)⟩⟩,0,13,11⟩
private theorem valid997 : (DeferredOrdinary13.table.getRow 997).map (fun r => r.p) = some p997 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p998 : TraceProfile := ⟨⟨11,7,(24955/65536),(5013/16384),(7185/32768),(3651340615/10000000000),⟨(105/64),(53/32)⟩⟩,0,13,11⟩
private theorem valid998 : (DeferredOrdinary13.table.getRow 998).map (fun r => r.p) = some p998 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1002 : TraceProfile := ⟨⟨11,7,(3149/8192),(19965/65536),(14193/65536),(3735348652/10000000000),⟨(53/32),(107/64)⟩⟩,0,13,11⟩
private theorem valid1002 : (DeferredOrdinary13.table.getRow 1002).map (fun r => r.p) = some p1002 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1008 : TraceProfile := ⟨⟨41,25,(47759/65536),(18443/65536),(8041/32768),(2161117992/10000000000),⟨(211/128),(213/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1008 : (DeferredOrdinary13.table.getRow 1008).map (fun r => r.p) = some p1008 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1012 : TraceProfile := ⟨⟨41,25,(24105/32768),(9181/32768),(15889/65536),(2245251042/10000000000),⟨(213/128),(215/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1012 : (DeferredOrdinary13.table.getRow 1012).map (fun r => r.p) = some p1012 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1016 : TraceProfile := ⟨⟨41,25,(12165/16384),(2285/8192),(15699/65536),(2328971321/10000000000),⟨(215/128),(217/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1016 : (DeferredOrdinary13.table.getRow 1016).map (fun r => r.p) = some p1016 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1023 : TraceProfile := ⟨⟨41,25,(49111/65536),(18199/65536),(15511/65536),(2411969275/10000000000),⟨(217/128),(219/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1023 : (DeferredOrdinary13.table.getRow 1023).map (fun r => r.p) = some p1023 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1030 : TraceProfile := ⟨⟨41,25,(24443/32768),(285/1024),(15605/65536),(2370444307/10000000000),⟨(27/16),(109/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1030 : (DeferredOrdinary13.table.getRow 1030).map (fun r => r.p) = some p1030 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1034 : TraceProfile := ⟨⟨41,25,(6167/8192),(9079/32768),(15419/65536),(2453260917/10000000000),⟨(109/64),(55/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1034 : (DeferredOrdinary13.table.getRow 1034).map (fun r => r.p) = some p1034 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1038 : TraceProfile := ⟨⟨41,25,(23767/32768),(18483/65536),(16179/65536),(2118863224/10000000000),⟨(105/64),(53/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1038 : (DeferredOrdinary13.table.getRow 1038).map (fun r => r.p) = some p1038 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1042 : TraceProfile := ⟨⟨41,25,(47985/65536),(9201/32768),(15985/65536),(2203287475/10000000000),⟨(53/32),(107/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1042 : (DeferredOrdinary13.table.getRow 1042).map (fun r => r.p) = some p1042 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1045 : TraceProfile := ⟨⟨11,7,(25665/65536),(4947/16384),(13847/65536),(3902012392/10000000000),⟨(27/16),(109/64)⟩⟩,0,13,11⟩
private theorem valid1045 : (DeferredOrdinary13.table.getRow 1045).map (fun r => r.p) = some p1045 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1046 : TraceProfile := ⟨⟨11,7,(12951/32768),(4925/16384),(6839/32768),(3984414587/10000000000),⟨(109/64),(55/32)⟩⟩,0,13,11⟩
private theorem valid1046 : (DeferredOrdinary13.table.getRow 1046).map (fun r => r.p) = some p1046 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1048 : TraceProfile := ⟨⟨41,25,(12503/16384),(4509/16384),(15145/65536),(2576197896/10000000000),⟨(221/128),(223/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1048 : (DeferredOrdinary13.table.getRow 1048).map (fun r => r.p) = some p1048 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1051 : TraceProfile := ⟨⟨41,25,(50463/65536),(17955/65536),(7483/32768),(2657352519/10000000000),⟨(223/128),(225/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1051 : (DeferredOrdinary13.table.getRow 1051).map (fun r => r.p) = some p1051 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1055 : TraceProfile := ⟨⟨41,25,(50913/65536),(17873/65536),(14789/65536),(2738190018/10000000000),⟨(225/128),(227/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1055 : (DeferredOrdinary13.table.getRow 1055).map (fun r => r.p) = some p1055 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1062 : TraceProfile := ⟨⟨41,25,(12841/16384),(139/512),(14615/65536),(2818264426/10000000000),⟨(227/128),(229/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1062 : (DeferredOrdinary13.table.getRow 1062).map (fun r => r.p) = some p1062 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1068 : TraceProfile := ⟨⟨11,7,(1641/4096),(1223/4096),(13429/65536),(4147559301/10000000000),⟨(55/32),(7/4)⟩⟩,0,13,11⟩
private theorem valid1068 : (DeferredOrdinary13.table.getRow 1068).map (fun r => r.p) = some p1068 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1069 : TraceProfile := ⟨⟨11,7,(13069/32768),(4903/16384),(13511/65536),(4066342119/10000000000),⟨(55/32),(111/64)⟩⟩,0,13,11⟩
private theorem valid1069 : (DeferredOrdinary13.table.getRow 1069).map (fun r => r.p) = some p1069 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1070 : TraceProfile := ⟨⟨11,7,(26493/65536),(19479/65536),(6633/32768),(4228376357/10000000000),⟨(111/64),(113/64)⟩⟩,0,13,11⟩
private theorem valid1070 : (DeferredOrdinary13.table.getRow 1070).map (fun r => r.p) = some p1070 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1071 : TraceProfile := ⟨⟨11,7,(26375/65536),(19523/65536),(13347/65536),(4147689684/10000000000),⟨(111/64),(7/4)⟩⟩,0,13,11⟩
private theorem valid1071 : (DeferredOrdinary13.table.getRow 1071).map (fun r => r.p) = some p1071 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1072 : TraceProfile := ⟨⟨11,7,(26729/65536),(19391/65536),(6553/32768),(4308599552/10000000000),⟨(7/4),(57/32)⟩⟩,0,13,11⟩
private theorem valid1072 : (DeferredOrdinary13.table.getRow 1072).map (fun r => r.p) = some p1072 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1075 : TraceProfile := ⟨⟨41,25,(51139/65536),(17833/65536),(7351/32768),(2778197667/10000000000),⟨(113/64),(57/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1075 : (DeferredOrdinary13.table.getRow 1075).map (fun r => r.p) = some p1075 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1079 : TraceProfile := ⟨⟨41,25,(51589/65536),(2219/8192),(14529/65536),(2858067406/10000000000),⟨(57/32),(115/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1079 : (DeferredOrdinary13.table.getRow 1079).map (fun r => r.p) = some p1079 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1082 : TraceProfile := ⟨⟨11,7,(13483/32768),(19303/65536),(3237/16384),(4388236322/10000000000),⟨(113/64),(115/64)⟩⟩,0,13,11⟩
private theorem valid1082 : (DeferredOrdinary13.table.getRow 1082).map (fun r => r.p) = some p1082 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1085 : TraceProfile := ⟨⟨41,25,(49787/65536),(18077/65536),(15235/65536),(2535354960/10000000000),⟨(55/32),(111/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1085 : (DeferredOrdinary13.table.getRow 1085).map (fun r => r.p) = some p1085 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1089 : TraceProfile := ⟨⟨41,25,(50237/65536),(4499/16384),(15055/65536),(2616835980/10000000000),⟨(111/64),(7/4)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1089 : (DeferredOrdinary13.table.getRow 1089).map (fun r => r.p) = some p1089 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1093 : TraceProfile := ⟨⟨11,7,(839/2048),(19347/65536),(6513/32768),(4308648028/10000000000),⟨(113/64),(57/32)⟩⟩,0,13,11⟩
private theorem valid1093 : (DeferredOrdinary13.table.getRow 1093).map (fun r => r.p) = some p1093 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1094 : TraceProfile := ⟨⟨11,7,(6771/16384),(19259/65536),(6435/32768),(4388293289/10000000000),⟨(57/32),(115/64)⟩⟩,0,13,11⟩
private theorem valid1094 : (DeferredOrdinary13.table.getRow 1094).map (fun r => r.p) = some p1094 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1096 : TraceProfile := ⟨⟨41,25,(52265/65536),(8815/32768),(14275/65536),(2976757811/10000000000),⟨(231/128),(233/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1096 : (DeferredOrdinary13.table.getRow 1096).map (fun r => r.p) = some p1096 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1099 : TraceProfile := ⟨⟨41,25,(13179/16384),(17549/65536),(3527/16384),(3058727622/10000000000),⟨(233/128),(235/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1099 : (DeferredOrdinary13.table.getRow 1099).map (fun r => r.p) = some p1099 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1102 : TraceProfile := ⟨⟨41,25,(6505/8192),(8835/32768),(14359/65536),(2937381418/10000000000),⟨(115/64),(29/16)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1102 : (DeferredOrdinary13.table.getRow 1102).map (fun r => r.p) = some p1102 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1106 : TraceProfile := ⟨⟨41,25,(26245/32768),(17589/65536),(14191/65536),(3016172876/10000000000),⟨(29/16),(117/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1106 : (DeferredOrdinary13.table.getRow 1106).map (fun r => r.p) = some p1106 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1124 : TraceProfile := ⟨⟨11,7,(4497/8192),(4705/16384),(14183/65536),(4175332206/10000000000),⟨(119/64),(15/8)⟩⟩,0,13,11⟩
private theorem valid1124 : (DeferredOrdinary13.table.getRow 1124).map (fun r => r.p) = some p1124 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1128 : TraceProfile := ⟨⟨41,25,(26817/32768),(17347/65536),(13703/65536),(3285373229/10000000000),⟨(119/64),(15/8)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1128 : (DeferredOrdinary13.table.getRow 1128).map (fun r => r.p) = some p1128 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1131 : TraceProfile := ⟨⟨11,7,(27439/65536),(19127/65536),(12639/65536),(4545980828/10000000000),⟨(115/64),(117/64)⟩⟩,0,13,11⟩
private theorem valid1131 : (DeferredOrdinary13.table.getRow 1131).map (fun r => r.p) = some p1131 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1132 : TraceProfile := ⟨⟨41,25,(9651/16384),(5413/16384),(13783/65536),(3789325952/10000000000),⟨(237/128),(239/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1132 : (DeferredOrdinary13.table.getRow 1132).map (fun r => r.p) = some p1132 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1133 : TraceProfile := ⟨⟨41,25,(19221/32768),(10851/32768),(13863/65536),(3749527491/10000000000),⟨(59/32),(119/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1133 : (DeferredOrdinary13.table.getRow 1133).map (fun r => r.p) = some p1133 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1137 : TraceProfile := ⟨⟨11,7,(27321/65536),(19171/65536),(3179/16384),(4467357037/10000000000),⟨(115/64),(29/16)⟩⟩,0,13,11⟩
private theorem valid1137 : (DeferredOrdinary13.table.getRow 1137).map (fun r => r.p) = some p1137 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1138 : TraceProfile := ⟨⟨11,7,(27557/65536),(19083/65536),(3141/16384),(4545975433/10000000000),⟨(29/16),(117/64)⟩⟩,0,13,11⟩
private theorem valid1138 : (DeferredOrdinary13.table.getRow 1138).map (fun r => r.p) = some p1138 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1146 : TraceProfile := ⟨⟨41,25,(4785/8192),(21753/65536),(1743/8192),(3709505928/10000000000),⟨(235/128),(237/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1146 : (DeferredOrdinary13.table.getRow 1146).map (fun r => r.p) = some p1146 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1150 : TraceProfile := ⟨⟨41,25,(26817/32768),(20957/65536),(7721/32768),(3464618509/10000000000),⟨(251/128),(253/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1150 : (DeferredOrdinary13.table.getRow 1150).map (fun r => r.p) = some p1150 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1153 : TraceProfile := ⟨⟨41,25,(26817/32768),(20859/65536),(3817/16384),(3566479020/10000000000),⟨(253/128),(255/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1153 : (DeferredOrdinary13.table.getRow 1153).map (fun r => r.p) = some p1153 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1160 : TraceProfile := ⟨⟨41,25,(26817/32768),(20713/65536),(3753/16384),(3717603397/10000000000),⟨2,(129/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1160 : (DeferredOrdinary13.table.getRow 1160).map (fun r => r.p) = some p1160 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1163 : TraceProfile := ⟨⟨41,25,(26817/32768),(2577/8192),(3711/16384),(3817334983/10000000000),⟨(129/64),(65/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1163 : (DeferredOrdinary13.table.getRow 1163).map (fun r => r.p) = some p1163 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1166 : TraceProfile := ⟨⟨41,25,(26817/32768),(5227/16384),(15355/65536),(3515649514/10000000000),⟨(63/32),(127/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1166 : (DeferredOrdinary13.table.getRow 1166).map (fun r => r.p) = some p1166 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1169 : TraceProfile := ⟨⟨41,25,(26817/32768),(17227/65536),(13467/65536),(3416321888/10000000000),⟨(241/128),(243/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1169 : (DeferredOrdinary13.table.getRow 1169).map (fun r => r.p) = some p1169 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1172 : TraceProfile := ⟨⟨41,25,(26817/32768),(17147/65536),(13313/65536),(3518388393/10000000000),⟨(243/128),(245/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1172 : (DeferredOrdinary13.table.getRow 1172).map (fun r => r.p) = some p1172 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1175 : TraceProfile := ⟨⟨41,25,(26817/32768),(17267/65536),(13545/65536),(3364966263/10000000000),⟨(15/8),(121/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1175 : (DeferredOrdinary13.table.getRow 1175).map (fun r => r.p) = some p1175 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1178 : TraceProfile := ⟨⟨41,25,(26817/32768),(17187/65536),(13389/65536),(3467504277/10000000000),⟨(121/64),(61/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1178 : (DeferredOrdinary13.table.getRow 1178).map (fun r => r.p) = some p1178 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1182 : TraceProfile := ⟨⟨41,25,(26817/32768),(17067/65536),(1645/8192),(3619709626/10000000000),⟨(245/128),(247/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1182 : (DeferredOrdinary13.table.getRow 1182).map (fun r => r.p) = some p1182 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1189 : TraceProfile := ⟨⟨41,25,(26817/32768),(16987/65536),(6505/32768),(3720169678/10000000000),⟨(247/128),(249/128)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1189 : (DeferredOrdinary13.table.getRow 1189).map (fun r => r.p) = some p1189 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1195 : TraceProfile := ⟨⟨41,25,(26817/32768),(17027/65536),(13085/65536),(3670022974/10000000000),⟨(123/64),(31/16)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1195 : (DeferredOrdinary13.table.getRow 1195).map (fun r => r.p) = some p1195 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1199 : TraceProfile := ⟨⟨41,25,(26817/32768),(4237/16384),(1617/8192),(3769987733/10000000000),⟨(31/16),(125/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1199 : (DeferredOrdinary13.table.getRow 1199).map (fun r => r.p) = some p1199 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1214 : TraceProfile := ⟨⟨41,25,(26817/32768),(16869/65536),(6395/32768),(3869106850/10000000000),⟨(125/64),(63/32)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1214 : (DeferredOrdinary13.table.getRow 1214).map (fun r => r.p) = some p1214 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1291 : TraceProfile := ⟨⟨41,25,(26817/32768),(2565/8192),(7339/32768),(3916213642/10000000000),⟨(65/32),(131/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1291 : (DeferredOrdinary13.table.getRow 1291).map (fun r => r.p) = some p1291 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1294 : TraceProfile := ⟨⟨41,25,(26817/32768),(2553/8192),(14515/65536),(4014271569/10000000000),⟨(131/64),(33/16)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1294 : (DeferredOrdinary13.table.getRow 1294).map (fun r => r.p) = some p1294 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1301 : TraceProfile := ⟨⟨41,25,(26817/32768),(10069/32768),(1755/8192),(4303676390/10000000000),⟨(67/32),(135/64)⟩⟩,(4789/32768),(1313/100),11⟩
private theorem valid1301 : (DeferredOrdinary13.table.getRow 1301).map (fun r => r.p) = some p1301 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1395 : TraceProfile := ⟨⟨11,7,(12193/32768),(21997/65536),(4915/16384),(1165810624/10000000000),⟨(5/4),(41/32)⟩⟩,0,13,11⟩
private theorem valid1395 : (DeferredOrdinary13.table.getRow 1395).map (fun r => r.p) = some p1395 :=
  OrdinaryCache.profile_eq (by decide +kernel)

def treePart01 : OrdinaryCache.Index DeferredOrdinary13.table.getRow := (.join 1093 (.join 1045 (.join 1008 (.join 996 (.join 994 (.join 991 (.one 987 p987 valid987) (.one 991 p991 valid991)) (.join 995 (.one 994 p994 valid994) (.one 995 p995 valid995))) (.join 998 (.join 997 (.one 996 p996 valid996) (.one 997 p997 valid997)) (.join 1002 (.one 998 p998 valid998) (.one 1002 p1002 valid1002)))) (.join 1030 (.join 1016 (.join 1012 (.one 1008 p1008 valid1008) (.one 1012 p1012 valid1012)) (.join 1023 (.one 1016 p1016 valid1016) (.one 1023 p1023 valid1023))) (.join 1038 (.join 1034 (.one 1030 p1030 valid1030) (.one 1034 p1034 valid1034)) (.join 1042 (.one 1038 p1038 valid1038) (.one 1042 p1042 valid1042))))) (.join 1070 (.join 1055 (.join 1048 (.join 1046 (.one 1045 p1045 valid1045) (.one 1046 p1046 valid1046)) (.join 1051 (.one 1048 p1048 valid1048) (.one 1051 p1051 valid1051))) (.join 1068 (.join 1062 (.one 1055 p1055 valid1055) (.one 1062 p1062 valid1062)) (.join 1069 (.one 1068 p1068 valid1068) (.one 1069 p1069 valid1069)))) (.join 1079 (.join 1072 (.join 1071 (.one 1070 p1070 valid1070) (.one 1071 p1071 valid1071)) (.join 1075 (.one 1072 p1072 valid1072) (.one 1075 p1075 valid1075))) (.join 1085 (.join 1082 (.one 1079 p1079 valid1079) (.one 1082 p1082 valid1082)) (.join 1089 (.one 1085 p1085 valid1085) (.one 1089 p1089 valid1089)))))) (.join 1160 (.join 1131 (.join 1102 (.join 1096 (.join 1094 (.one 1093 p1093 valid1093) (.one 1094 p1094 valid1094)) (.join 1099 (.one 1096 p1096 valid1096) (.one 1099 p1099 valid1099))) (.join 1124 (.join 1106 (.one 1102 p1102 valid1102) (.one 1106 p1106 valid1106)) (.join 1128 (.one 1124 p1124 valid1124) (.one 1128 p1128 valid1128)))) (.join 1138 (.join 1133 (.join 1132 (.one 1131 p1131 valid1131) (.one 1132 p1132 valid1132)) (.join 1137 (.one 1133 p1133 valid1133) (.one 1137 p1137 valid1137))) (.join 1150 (.join 1146 (.one 1138 p1138 valid1138) (.one 1146 p1146 valid1146)) (.join 1153 (.one 1150 p1150 valid1150) (.one 1153 p1153 valid1153))))) (.join 1189 (.join 1172 (.join 1166 (.join 1163 (.one 1160 p1160 valid1160) (.one 1163 p1163 valid1163)) (.join 1169 (.one 1166 p1166 valid1166) (.one 1169 p1169 valid1169))) (.join 1178 (.join 1175 (.one 1172 p1172 valid1172) (.one 1175 p1175 valid1175)) (.join 1182 (.one 1178 p1178 valid1178) (.one 1182 p1182 valid1182)))) (.join 1291 (.join 1199 (.join 1195 (.one 1189 p1189 valid1189) (.one 1195 p1195 valid1195)) (.join 1214 (.one 1199 p1199 valid1199) (.one 1214 p1214 valid1214))) (.join 1301 (.join 1294 (.one 1291 p1291 valid1291) (.one 1294 p1294 valid1294)) (.join 1395 (.one 1301 p1301 valid1301) (.one 1395 p1395 valid1395)))))))

end Borcea.LowDegreeCover.CachedOrdinary13
