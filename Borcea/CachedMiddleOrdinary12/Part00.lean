import Borcea.OrdinaryCache
import Borcea.CachedTailOrdinary12

namespace Borcea.LowDegreeCover.CachedMiddleOrdinary12
open FiniteCells FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

private def p19 : TraceProfile := ⟨⟨11,7,(1637/8192),(21023/65536),(15757/32768),(-2963696196/10000000000),⟨(21/32),(45/64)⟩⟩,0,12,10⟩
private theorem valid19 : (CachedTailOrdinary12.table.getRow 19).map (fun r => r.p) = some p19 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p21 : TraceProfile := ⟨⟨11,7,(14601/65536),(2721/8192),(29747/65536),(-2405858854/10000000000),⟨(47/64),(25/32)⟩⟩,0,12,10⟩
private theorem valid21 : (CachedTailOrdinary12.table.getRow 21).map (fun r => r.p) = some p21 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p22 : TraceProfile := ⟨⟨11,7,(969/4096),(11043/32768),(28697/65536),(-2070547264/10000000000),⟨(25/32),(53/64)⟩⟩,0,12,10⟩
private theorem valid22 : (CachedTailOrdinary12.table.getRow 22).map (fun r => r.p) = some p22 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p23 : TraceProfile := ⟨⟨11,7,(8053/32768),(5563/16384),(14003/32768),(-1847143243/10000000000),⟨(13/16),(55/64)⟩⟩,0,12,10⟩
private theorem valid23 : (CachedTailOrdinary12.table.getRow 23).map (fun r => r.p) = some p23 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p24 : TraceProfile := ⟨⟨11,7,(8505/32768),(22435/65536),(3373/8192),(-1514190608/10000000000),⟨(55/64),(29/32)⟩⟩,0,12,10⟩
private theorem valid24 : (CachedTailOrdinary12.table.getRow 24).map (fun r => r.p) = some p24 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p25 : TraceProfile := ⟨⟨11,7,(4403/16384),(22519/65536),(26315/65536),(-1293457537/10000000000),⟨(57/64),(15/16)⟩⟩,0,12,10⟩
private theorem valid25 : (CachedTailOrdinary12.table.getRow 25).map (fun r => r.p) = some p25 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p31 : TraceProfile := ⟨⟨11,7,(31611/65536),(16553/65536),(21685/65536),(36566678/10000000000),⟨(9/8),(75/64)⟩⟩,0,12,10⟩
private theorem valid31 : (CachedTailOrdinary12.table.getRow 31).map (fun r => r.p) = some p31 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p33 : TraceProfile := ⟨⟨11,7,(18515/65536),(353/1024),(25331/65536),(-965118047/10000000000),⟨(15/16),(63/64)⟩⟩,0,12,10⟩
private theorem valid33 : (CachedTailOrdinary12.table.getRow 33).map (fun r => r.p) = some p33 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p34 : TraceProfile := ⟨⟨11,7,(19117/65536),(22609/65536),(12345/32768),(-748558072/10000000000),⟨(31/32),(65/64)⟩⟩,0,12,10⟩
private theorem valid34 : (CachedTailOrdinary12.table.getRow 34).map (fun r => r.p) = some p34 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p38 : TraceProfile := ⟨⟨11,7,(10311/32768),(11279/32768),(23145/65536),(-205148305/10000000000),⟨(67/64),(35/32)⟩⟩,0,12,10⟩
private theorem valid38 : (CachedTailOrdinary12.table.getRow 38).map (fun r => r.p) = some p38 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p39 : TraceProfile := ⟨⟨11,7,(16773/32768),(8195/32768),(10223/32768),(440440418/10000000000),⟨(77/64),(79/64)⟩⟩,0,12,10⟩
private theorem valid39 : (CachedTailOrdinary12.table.getRow 39).map (fun r => r.p) = some p39 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p43 : TraceProfile := ⟨⟨11,7,(16343/32768),(4117/16384),(5247/16384),(228023303/10000000000),⟨(75/64),(77/64)⟩⟩,0,12,10⟩
private theorem valid43 : (CachedTailOrdinary12.table.getRow 43).map (fun r => r.p) = some p43 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p45 : TraceProfile := ⟨⟨11,7,(8279/16384),(8215/32768),(20715/65536),(324799794/10000000000),⟨(19/16),(39/32)⟩⟩,0,12,10⟩
private theorem valid45 : (CachedTailOrdinary12.table.getRow 45).map (fun r => r.p) = some p45 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p48 : TraceProfile := ⟨⟨11,7,(10763/32768),(2809/8192),(11129/32768),(147643424/10000000000),⟨(35/32),(73/64)⟩⟩,0,12,10⟩
private theorem valid48 : (CachedTailOrdinary12.table.getRow 48).map (fun r => r.p) = some p48 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p49 : TraceProfile := ⟨⟨11,7,(21977/65536),(1401/4096),(21827/65536),(227371050/10000000000),⟨(9/8),(37/32)⟩⟩,0,12,10⟩
private theorem valid49 : (CachedTailOrdinary12.table.getRow 49).map (fun r => r.p) = some p49 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p51 : TraceProfile := ⟨⟨11,7,(11139/32768),(11187/32768),(21543/65536),(345559398/10000000000),⟨(73/64),(75/64)⟩⟩,0,12,10⟩
private theorem valid51 : (CachedTailOrdinary12.table.getRow 51).map (fun r => r.p) = some p51 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p54 : TraceProfile := ⟨⟨11,7,(23783/65536),(11059/32768),(20181/65536),(931611469/10000000000),⟨(39/32),(5/4)⟩⟩,0,12,10⟩
private theorem valid54 : (CachedTailOrdinary12.table.getRow 54).map (fun r => r.p) = some p54 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p56 : TraceProfile := ⟨⟨11,7,(715/2048),(2785/8192),(5247/16384),(579857306/10000000000),⟨(75/64),(77/64)⟩⟩,0,12,10⟩
private theorem valid56 : (CachedTailOrdinary12.table.getRow 56).map (fun r => r.p) = some p56 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p59 : TraceProfile := ⟨⟨11,7,(11967/32768),(2761/8192),(20049/65536),(897713689/10000000000),⟨(79/64),(5/4)⟩⟩,0,12,10⟩
private theorem valid59 : (CachedTailOrdinary12.table.getRow 59).map (fun r => r.p) = some p59 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p62 : TraceProfile := ⟨⟨11,7,(2559/8192),(2821/8192),(91/256),(-326055029/10000000000),⟨(67/64),(69/64)⟩⟩,0,12,10⟩
private theorem valid62 : (CachedTailOrdinary12.table.getRow 62).map (fun r => r.p) = some p62 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p64 : TraceProfile := ⟨⟨11,7,(20773/65536),(11273/32768),(22995/65536),(-220411014/10000000000),⟨(17/16),(35/32)⟩⟩,0,12,10⟩
private theorem valid64 : (CachedTailOrdinary12.table.getRow 64).map (fun r => r.p) = some p64 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p66 : TraceProfile := ⟨⟨11,7,(9935/32768),(22599/65536),(23907/65536),(-538949997/10000000000),⟨(65/64),(67/64)⟩⟩,0,12,10⟩
private theorem valid66 : (CachedTailOrdinary12.table.getRow 66).map (fun r => r.p) = some p66 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p68 : TraceProfile := ⟨⟨11,7,(20171/65536),(11293/32768),(1475/4096),(-432248184/10000000000),⟨(33/32),(17/16)⟩⟩,0,12,10⟩
private theorem valid68 : (CachedTailOrdinary12.table.getRow 68).map (fun r => r.p) = some p68 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p71 : TraceProfile := ⟨⟨11,7,(4591/16384),(2823/8192),(25493/65536),(-1080385466/10000000000),⟨(15/16),(31/32)⟩⟩,0,12,10⟩
private theorem valid71 : (CachedTailOrdinary12.table.getRow 71).map (fun r => r.p) = some p71 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p73 : TraceProfile := ⟨⟨11,7,(18665/65536),(22599/65536),(12585/32768),(-971133851/10000000000),⟨(61/64),(63/64)⟩⟩,0,12,10⟩
private theorem valid73 : (CachedTailOrdinary12.table.getRow 73).map (fun r => r.p) = some p73 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p75 : TraceProfile := ⟨⟨11,7,(18967/65536),(22607/65536),(24849/65536),(-862330918/10000000000),⟨(31/32),1⟩⟩,0,12,10⟩
private theorem valid75 : (CachedTailOrdinary12.table.getRow 75).map (fun r => r.p) = some p75 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p77 : TraceProfile := ⟨⟨11,7,(4817/16384),(11305/32768),(6133/16384),(-754049327/10000000000),⟨(63/64),(65/64)⟩⟩,0,12,10⟩
private theorem valid77 : (CachedTailOrdinary12.table.getRow 77).map (fun r => r.p) = some p77 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p86 : TraceProfile := ⟨⟨11,7,(21375/65536),(22489/65536),(5601/16384),(-8381325/10000000000),⟨(35/32),(9/8)⟩⟩,0,12,10⟩
private theorem valid86 : (CachedTailOrdinary12.table.getRow 86).map (fun r => r.p) = some p86 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p88 : TraceProfile := ⟨⟨11,7,(5419/16384),(11227/32768),(11057/32768),(109181951/10000000000),⟨(71/64),(73/64)⟩⟩,0,12,10⟩
private theorem valid88 : (CachedTailOrdinary12.table.getRow 88).map (fun r => r.p) = some p88 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p100 : TraceProfile := ⟨⟨11,7,(11365/32768),(22305/65536),(21125/65536),(427120161/10000000000),⟨(75/64),(19/16)⟩⟩,0,12,10⟩
private theorem valid100 : (CachedTailOrdinary12.table.getRow 100).map (fun r => r.p) = some p100 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p102 : TraceProfile := ⟨⟨11,7,(23031/65536),(22255/65536),(20851/65536),(544715063/10000000000),⟨(19/16),(77/64)⟩⟩,0,12,10⟩
private theorem valid102 : (CachedTailOrdinary12.table.getRow 102).map (fun r => r.p) = some p102 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p105 : TraceProfile := ⟨⟨41,25,(6407/16384),(20387/65536),(18069/65536),(697287473/10000000000),⟨(157/128),(159/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid105 : (CachedTailOrdinary12.table.getRow 105).map (fun r => r.p) = some p105 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p110 : TraceProfile := ⟨⟨41,25,(25303/65536),(20439/65536),(9149/32768),(594373378/10000000000),⟨(155/128),(157/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid110 : (CachedTailOrdinary12.table.getRow 110).map (fun r => r.p) = some p110 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p113 : TraceProfile := ⟨⟨41,25,(12895/32768),(2545/8192),(4489/16384),(748506000/10000000000),⟨(79/64),(5/4)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid113 : (CachedTailOrdinary12.table.getRow 113).map (fun r => r.p) = some p113 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p119 : TraceProfile := ⟨⟨11,7,(23633/65536),(22147/65536),(20313/65536),(780351369/10000000000),⟨(39/32),(79/64)⟩⟩,0,12,10⟩
private theorem valid119 : (CachedTailOrdinary12.table.getRow 119).map (fun r => r.p) = some p119 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p127 : TraceProfile := ⟨⟨41,25,(24655/65536),(2567/8192),(18765/65536),(422130983/10000000000),⟨(151/128),(153/128)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid127 : (CachedTailOrdinary12.table.getRow 127).map (fun r => r.p) = some p127 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p133 : TraceProfile := ⟨⟨41,25,(12733/32768),(20413/65536),(18183/65536),(645918015/10000000000),⟨(39/32),(79/64)⟩⟩,(10377/65536),(1212/100),10⟩
private theorem valid133 : (CachedTailOrdinary12.table.getRow 133).map (fun r => r.p) = some p133 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p201 : TraceProfile := ⟨⟨11,7,(3989/16384),(11107/32768),(14089/32768),(-1967906904/10000000000),⟨(13/16),(27/32)⟩⟩,0,12,10⟩
private theorem valid201 : (CachedTailOrdinary12.table.getRow 201).map (fun r => r.p) = some p201 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p203 : TraceProfile := ⟨⟨11,7,(16257/65536),(22287/65536),(13917/32768),(-1855725158/10000000000),⟨(53/64),(55/64)⟩⟩,0,12,10⟩
private theorem valid203 : (CachedTailOrdinary12.table.getRow 203).map (fun r => r.p) = some p203 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p205 : TraceProfile := ⟨⟨11,7,(17461/65536),(22501/65536),(26481/65536),(-1410743126/10000000000),⟨(57/64),(59/64)⟩⟩,0,12,10⟩
private theorem valid205 : (CachedTailOrdinary12.table.getRow 205).map (fun r => r.p) = some p205 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p207 : TraceProfile := ⟨⟨11,7,(8881/32768),(22535/65536),(26149/65536),(-1300384063/10000000000),⟨(29/32),(15/16)⟩⟩,0,12,10⟩
private theorem valid207 : (CachedTailOrdinary12.table.getRow 207).map (fun r => r.p) = some p207 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p209 : TraceProfile := ⟨⟨11,7,(16859/65536),(11205/32768),(27153/65536),(-1632558569/10000000000),⟨(55/64),(57/64)⟩⟩,0,12,10⟩
private theorem valid209 : (CachedTailOrdinary12.table.getRow 209).map (fun r => r.p) = some p209 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p211 : TraceProfile := ⟨⟨11,7,(2145/8192),(22459/65536),(26815/65536),(-1521393011/10000000000),⟨(7/8),(29/32)⟩⟩,0,12,10⟩
private theorem valid211 : (CachedTailOrdinary12.table.getRow 211).map (fun r => r.p) = some p211 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p214 : TraceProfile := ⟨⟨11,7,(7677/32768),(22039/65536),(28871/65536),(-2191831820/10000000000),⟨(25/32),(13/16)⟩⟩,0,12,10⟩
private theorem valid214 : (CachedTailOrdinary12.table.getRow 214).map (fun r => r.p) = some p214 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p216 : TraceProfile := ⟨⟨11,7,(15655/65536),(22131/65536),(7131/16384),(-2079802607/10000000000),⟨(51/64),(53/64)⟩⟩,0,12,10⟩
private theorem valid216 : (CachedTailOrdinary12.table.getRow 216).map (fun r => r.p) = some p216 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p346 : TraceProfile := ⟨⟨11,7,(10053/16384),(15579/65536),(4891/16384),(1645614428/10000000000),⟨(23/16),(95/64)⟩⟩,0,12,10⟩
private theorem valid346 : (CachedTailOrdinary12.table.getRow 346).map (fun r => r.p) = some p346 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p351 : TraceProfile := ⟨⟨11,7,(11413/32768),(20829/65536),(16093/65536),(2957317843/10000000000),⟨(95/64),(49/32)⟩⟩,0,12,10⟩
private theorem valid351 : (CachedTailOrdinary12.table.getRow 351).map (fun r => r.p) = some p351 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p352 : TraceProfile := ⟨⟨11,7,(5825/16384),(5165/16384),(7845/32768),(3134466401/10000000000),⟨(97/64),(25/16)⟩⟩,0,12,10⟩
private theorem valid352 : (CachedTailOrdinary12.table.getRow 352).map (fun r => r.p) = some p352 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p367 : TraceProfile := ⟨⟨11,7,(35073/65536),(19083/65536),(14699/65536),(4024316735/10000000000),⟨(115/64),(59/32)⟩⟩,0,12,10⟩
private theorem valid367 : (CachedTailOrdinary12.table.getRow 367).map (fun r => r.p) = some p367 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p405 : TraceProfile := ⟨⟨11,7,(4403/8192),(19039/65536),(3653/16384),(4022286367/10000000000),⟨(29/16),(59/32)⟩⟩,0,12,10⟩
private theorem valid405 : (CachedTailOrdinary12.table.getRow 405).map (fun r => r.p) = some p405 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p442 : TraceProfile := ⟨⟨11,7,(38837/65536),(17259/65536),(11469/65536),(5705727669/10000000000),⟨(137/64),(139/64)⟩⟩,0,12,10⟩
private theorem valid442 : (CachedTailOrdinary12.table.getRow 442).map (fun r => r.p) = some p442 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p445 : TraceProfile := ⟨⟨11,7,(38837/65536),(17179/65536),(5671/32768),(5789575060/10000000000),⟨(69/32),(35/16)⟩⟩,0,12,10⟩
private theorem valid445 : (CachedTailOrdinary12.table.getRow 445).map (fun r => r.p) = some p445 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p451 : TraceProfile := ⟨⟨11,7,(36729/65536),(18603/65536),(6885/32768),(4405787882/10000000000),⟨(121/64),(123/64)⟩⟩,0,12,10⟩
private theorem valid451 : (CachedTailOrdinary12.table.getRow 451).map (fun r => r.p) = some p451 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p454 : TraceProfile := ⟨⟨11,7,(18515/32768),(4629/16384),(13609/65536),(4480983051/10000000000),⟨(61/32),(31/16)⟩⟩,0,12,10⟩
private theorem valid454 : (CachedTailOrdinary12.table.getRow 454).map (fun r => r.p) = some p454 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p463 : TraceProfile := ⟨⟨11,7,(19117/32768),(18173/65536),(6495/32768),(4776963772/10000000000),⟨(63/32),2⟩⟩,0,12,10⟩
private theorem valid463 : (CachedTailOrdinary12.table.getRow 463).map (fun r => r.p) = some p463 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p469 : TraceProfile := ⟨⟨11,7,(9709/16384),(18003/65536),(6347/32768),(4922120890/10000000000),⟨2,(65/32)⟩⟩,0,12,10⟩
private theorem valid469 : (CachedTailOrdinary12.table.getRow 469).map (fun r => r.p) = some p469 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p481 : TraceProfile := ⟨⟨11,7,(38837/65536),(17835/65536),(12407/65536),(5100882964/10000000000),⟨(65/32),(33/16)⟩⟩,0,12,10⟩
private theorem valid481 : (CachedTailOrdinary12.table.getRow 481).map (fun r => r.p) = some p481 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p484 : TraceProfile := ⟨⟨11,7,(38837/65536),(2219/8192),(12267/65536),(5189218860/10000000000),⟨(131/64),(133/64)⟩⟩,0,12,10⟩
private theorem valid484 : (CachedTailOrdinary12.table.getRow 484).map (fun r => r.p) = some p484 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p488 : TraceProfile := ⟨⟨11,7,(38837/65536),(17669/65536),(12129/65536),(5276918408/10000000000),⟨(33/16),(67/32)⟩⟩,0,12,10⟩
private theorem valid488 : (CachedTailOrdinary12.table.getRow 488).map (fun r => r.p) = some p488 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p491 : TraceProfile := ⟨⟨11,7,(38837/65536),(8793/32768),(11993/65536),(5363988900/10000000000),⟨(133/64),(135/64)⟩⟩,0,12,10⟩
private theorem valid491 : (CachedTailOrdinary12.table.getRow 491).map (fun r => r.p) = some p491 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p495 : TraceProfile := ⟨⟨11,7,(38837/65536),(8711/32768),(11727/65536),(5536113791/10000000000),⟨(135/64),(137/64)⟩⟩,0,12,10⟩
private theorem valid495 : (CachedTailOrdinary12.table.getRow 495).map (fun r => r.p) = some p495 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p498 : TraceProfile := ⟨⟨11,7,(38837/65536),(4335/16384),(11597/65536),(5621260731/10000000000),⟨(17/8),(69/32)⟩⟩,0,12,10⟩
private theorem valid498 : (CachedTailOrdinary12.table.getRow 498).map (fun r => r.p) = some p498 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p519 : TraceProfile := ⟨⟨11,7,(38837/65536),(16861/65536),(1357/8192),(6118952237/10000000000),⟨(71/32),(9/4)⟩⟩,0,12,10⟩
private theorem valid519 : (CachedTailOrdinary12.table.getRow 519).map (fun r => r.p) = some p519 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p522 : TraceProfile := ⟨⟨11,7,(38837/65536),(16783/65536),(10739/65536),(6199801882/10000000000),⟨(143/64),(145/64)⟩⟩,0,12,10⟩
private theorem valid522 : (CachedTailOrdinary12.table.getRow 522).map (fun r => r.p) = some p522 :=
  OrdinaryCache.profile_eq (by decide +kernel)

def treePart00 : OrdinaryCache.Index CachedTailOrdinary12.table.getRow := (.join 110 (.join 54 (.join 34 (.join 24 (.join 22 (.join 21 (.one 19 p19 valid19) (.one 21 p21 valid21)) (.join 23 (.one 22 p22 valid22) (.one 23 p23 valid23))) (.join 31 (.join 25 (.one 24 p24 valid24) (.one 25 p25 valid25)) (.join 33 (.one 31 p31 valid31) (.one 33 p33 valid33)))) (.join 45 (.join 39 (.join 38 (.one 34 p34 valid34) (.one 38 p38 valid38)) (.join 43 (.one 39 p39 valid39) (.one 43 p43 valid43))) (.join 49 (.join 48 (.one 45 p45 valid45) (.one 48 p48 valid48)) (.join 51 (.one 49 p49 valid49) (.one 51 p51 valid51))))) (.join 73 (.join 64 (.join 59 (.join 56 (.one 54 p54 valid54) (.one 56 p56 valid56)) (.join 62 (.one 59 p59 valid59) (.one 62 p62 valid62))) (.join 68 (.join 66 (.one 64 p64 valid64) (.one 66 p66 valid66)) (.join 71 (.one 68 p68 valid68) (.one 71 p71 valid71)))) (.join 88 (.join 77 (.join 75 (.one 73 p73 valid73) (.one 75 p75 valid75)) (.join 86 (.one 77 p77 valid77) (.one 86 p86 valid86))) (.join 102 (.join 100 (.one 88 p88 valid88) (.one 100 p100 valid100)) (.join 105 (.one 102 p102 valid102) (.one 105 p105 valid105)))))) (.join 367 (.join 207 (.join 133 (.join 119 (.join 113 (.one 110 p110 valid110) (.one 113 p113 valid113)) (.join 127 (.one 119 p119 valid119) (.one 127 p127 valid127))) (.join 203 (.join 201 (.one 133 p133 valid133) (.one 201 p201 valid201)) (.join 205 (.one 203 p203 valid203) (.one 205 p205 valid205)))) (.join 216 (.join 211 (.join 209 (.one 207 p207 valid207) (.one 209 p209 valid209)) (.join 214 (.one 211 p211 valid211) (.one 214 p214 valid214))) (.join 351 (.join 346 (.one 216 p216 valid216) (.one 346 p346 valid346)) (.join 352 (.one 351 p351 valid351) (.one 352 p352 valid352))))) (.join 481 (.join 451 (.join 442 (.join 405 (.one 367 p367 valid367) (.one 405 p405 valid405)) (.join 445 (.one 442 p442 valid442) (.one 445 p445 valid445))) (.join 463 (.join 454 (.one 451 p451 valid451) (.one 454 p454 valid454)) (.join 469 (.one 463 p463 valid463) (.one 469 p469 valid469)))) (.join 495 (.join 488 (.join 484 (.one 481 p481 valid481) (.one 484 p484 valid484)) (.join 491 (.one 488 p488 valid488) (.one 491 p491 valid491))) (.join 519 (.join 498 (.one 495 p495 valid495) (.one 498 p498 valid498)) (.join 522 (.one 519 p519 valid519) (.one 522 p522 valid522)))))))

end Borcea.LowDegreeCover.CachedMiddleOrdinary12
