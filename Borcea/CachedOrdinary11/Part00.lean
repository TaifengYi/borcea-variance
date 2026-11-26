import Borcea.OrdinaryCache
import Borcea.DeferredOrdinary11

namespace Borcea.LowDegreeCover.CachedOrdinary11
open FiniteCells FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

private def p0 : TraceProfile := ⟨⟨11,7,(13335/65536),(5907/32768),(9309/16384),(-4863319714/10000000000),⟨(25/64),(7/16)⟩⟩,0,11,9⟩
private theorem valid0 : (DeferredOrdinary11.table.getRow 0).map (fun r => r.p) = some p0 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p1 : TraceProfile := ⟨⟨11,7,(14341/65536),(12421/65536),(36621/65536),(-4689485632/10000000000),⟨(27/64),(15/32)⟩⟩,0,11,9⟩
private theorem valid1 : (DeferredOrdinary11.table.getRow 1).map (fun r => r.p) = some p1 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p6 : TraceProfile := ⟨⟨11,7,(10989/65536),(4865/16384),(16985/32768),(-3727497906/10000000000),⟨(35/64),(19/32)⟩⟩,0,11,9⟩
private theorem valid6 : (DeferredOrdinary11.table.getRow 6).map (fun r => r.p) = some p6 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p7 : TraceProfile := ⟨⟨11,7,(11591/65536),(9987/32768),(8319/16384),(-3512406828/10000000000),⟨(37/64),(5/8)⟩⟩,0,11,9⟩
private theorem valid7 : (DeferredOrdinary11.table.getRow 7).map (fun r => r.p) = some p7 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p8 : TraceProfile := ⟨⟨11,7,(9483/65536),(4479/16384),(17829/32768),(-4247113204/10000000000),⟨(15/32),(33/64)⟩⟩,0,11,9⟩
private theorem valid8 : (DeferredOrdinary11.table.getRow 8).map (fun r => r.p) = some p8 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p9 : TraceProfile := ⟨⟨11,7,(10085/65536),(18579/65536),(34993/65536),(-4042619937/10000000000),⟨(1/2),(35/64)⟩⟩,0,11,9⟩
private theorem valid9 : (DeferredOrdinary11.table.getRow 9).map (fun r => r.p) = some p9 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p13 : TraceProfile := ⟨⟨11,7,(3145/8192),(4161/16384),(26315/65536),(-1480488142/10000000000),⟨(57/64),(15/16)⟩⟩,0,11,9⟩
private theorem valid13 : (DeferredOrdinary11.table.getRow 13).map (fun r => r.p) = some p13 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p14 : TraceProfile := ⟨⟨11,7,(22149/65536),(16325/65536),(28697/65536),(-2212837905/10000000000),⟨(25/32),(53/64)⟩⟩,0,11,9⟩
private theorem valid14 : (DeferredOrdinary11.table.getRow 14).map (fun r => r.p) = some p14 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p16 : TraceProfile := ⟨⟨11,7,(13999/65536),(21503/65536),(7613/16384),(-2629435983/10000000000),⟨(45/64),(3/4)⟩⟩,0,11,9⟩
private theorem valid16 : (DeferredOrdinary11.table.getRow 16).map (fun r => r.p) = some p16 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p17 : TraceProfile := ⟨⟨11,7,(14601/65536),(2721/8192),(29747/65536),(-2405926906/10000000000),⟨(47/64),(25/32)⟩⟩,0,11,9⟩
private theorem valid17 : (DeferredOrdinary11.table.getRow 17).map (fun r => r.p) = some p17 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p18 : TraceProfile := ⟨⟨11,7,(8505/32768),(22435/65536),(3373/8192),(-1514072921/10000000000),⟨(55/64),(29/32)⟩⟩,0,11,9⟩
private theorem valid18 : (DeferredOrdinary11.table.getRow 18).map (fun r => r.p) = some p18 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p19 : TraceProfile := ⟨⟨11,7,(4403/16384),(22519/65536),(26315/65536),(-1293573980/10000000000),⟨(57/64),(15/16)⟩⟩,0,11,9⟩
private theorem valid19 : (DeferredOrdinary11.table.getRow 19).map (fun r => r.p) = some p19 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p20 : TraceProfile := ⟨⟨11,7,(969/4096),(11043/32768),(28697/65536),(-2070442033/10000000000),⟨(25/32),(53/64)⟩⟩,0,11,9⟩
private theorem valid20 : (DeferredOrdinary11.table.getRow 20).map (fun r => r.p) = some p20 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p21 : TraceProfile := ⟨⟨11,7,(8053/32768),(5563/16384),(14003/32768),(-1847198955/10000000000),⟨(13/16),(55/64)⟩⟩,0,11,9⟩
private theorem valid21 : (DeferredOrdinary11.table.getRow 21).map (fun r => r.p) = some p21 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p24 : TraceProfile := ⟨⟨11,7,(32901/65536),(16449/65536),(20851/65536),(327958273/10000000000),⟨(75/64),(39/32)⟩⟩,0,11,9⟩
private theorem valid24 : (DeferredOrdinary11.table.getRow 24).map (fun r => r.p) = some p24 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p25 : TraceProfile := ⟨⟨11,7,(33761/65536),(16369/65536),(20313/65536),(519561715/10000000000),⟨(77/64),(5/4)⟩⟩,0,11,9⟩
private theorem valid25 : (DeferredOrdinary11.table.getRow 25).map (fun r => r.p) = some p25 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p27 : TraceProfile := ⟨⟨11,7,(31611/65536),(16553/65536),(21685/65536),(36500632/10000000000),⟨(9/8),(75/64)⟩⟩,0,11,9⟩
private theorem valid27 : (DeferredOrdinary11.table.getRow 27).map (fun r => r.p) = some p27 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p28 : TraceProfile := ⟨⟨11,7,(13225/32768),(8349/32768),(25331/65536),(-1169999858/10000000000),⟨(15/16),(63/64)⟩⟩,0,11,9⟩
private theorem valid28 : (DeferredOrdinary11.table.getRow 28).map (fun r => r.p) = some p28 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p29 : TraceProfile := ⟨⟨11,7,(13655/32768),(16711/65536),(12345/32768),(-964694598/10000000000),⟨(31/32),(65/64)⟩⟩,0,11,9⟩
private theorem valid29 : (DeferredOrdinary11.table.getRow 29).map (fun r => r.p) = some p29 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p30 : TraceProfile := ⟨⟨11,7,(18515/65536),(353/1024),(25331/65536),(-965106808/10000000000),⟨(15/16),(63/64)⟩⟩,0,11,9⟩
private theorem valid30 : (DeferredOrdinary11.table.getRow 30).map (fun r => r.p) = some p30 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p31 : TraceProfile := ⟨⟨11,7,(19117/65536),(22609/65536),(12345/32768),(-748479142/10000000000),⟨(31/32),(65/64)⟩⟩,0,11,9⟩
private theorem valid31 : (DeferredOrdinary11.table.getRow 31).map (fun r => r.p) = some p31 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p32 : TraceProfile := ⟨⟨11,7,(5005/16384),(22593/65536),(23753/65536),(-427400197/10000000000),⟨(65/64),(17/16)⟩⟩,0,11,9⟩
private theorem valid32 : (DeferredOrdinary11.table.getRow 32).map (fun r => r.p) = some p32 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p33 : TraceProfile := ⟨⟨11,7,(20883/65536),(7629/32768),(32221/65536),(-3386238773/10000000000),⟨(5/8),(43/64)⟩⟩,0,11,9⟩
private theorem valid33 : (DeferredOrdinary11.table.getRow 33).map (fun r => r.p) = some p33 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p35 : TraceProfile := ⟨⟨11,7,(6247/32768),(20643/65536),(32221/65536),(-3184628924/10000000000),⟨(5/8),(43/64)⟩⟩,0,11,9⟩
private theorem valid35 : (DeferredOrdinary11.table.getRow 35).map (fun r => r.p) = some p35 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p36 : TraceProfile := ⟨⟨11,7,(1637/8192),(21023/65536),(15757/32768),(-2963845371/10000000000),⟨(21/32),(45/64)⟩⟩,0,11,9⟩
private theorem valid36 : (DeferredOrdinary11.table.getRow 36).map (fun r => r.p) = some p36 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p37 : TraceProfile := ⟨⟨11,7,(10311/32768),(11279/32768),(23145/65536),(-205174138/10000000000),⟨(67/64),(35/32)⟩⟩,0,11,9⟩
private theorem valid37 : (DeferredOrdinary11.table.getRow 37).map (fun r => r.p) = some p37 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p38 : TraceProfile := ⟨⟨11,7,(10763/32768),(2809/8192),(11129/32768),(147598084/10000000000),⟨(35/32),(73/64)⟩⟩,0,11,9⟩
private theorem valid38 : (DeferredOrdinary11.table.getRow 38).map (fun r => r.p) = some p38 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p39 : TraceProfile := ⟨⟨11,7,(1383/4096),(22395/65536),(21685/65536),(381795129/10000000000),⟨(9/8),(75/64)⟩⟩,0,11,9⟩
private theorem valid39 : (DeferredOrdinary11.table.getRow 39).map (fun r => r.p) = some p39 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p40 : TraceProfile := ⟨⟨11,7,(16343/32768),(4117/16384),(5247/16384),(228029671/10000000000),⟨(75/64),(77/64)⟩⟩,0,11,9⟩
private theorem valid40 : (DeferredOrdinary11.table.getRow 40).map (fun r => r.p) = some p40 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p42 : TraceProfile := ⟨⟨11,7,(8279/16384),(8215/32768),(20715/65536),(324782464/10000000000),⟨(19/16),(39/32)⟩⟩,0,11,9⟩
private theorem valid42 : (DeferredOrdinary11.table.getRow 42).map (fun r => r.p) = some p42 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p44 : TraceProfile := ⟨⟨11,7,(16773/32768),(8195/32768),(10223/32768),(420945402/10000000000),⟨(77/64),(79/64)⟩⟩,0,11,9⟩
private theorem valid44 : (DeferredOrdinary11.table.getRow 44).map (fun r => r.p) = some p44 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p46 : TraceProfile := ⟨⟨11,7,(4247/8192),(4087/16384),(20181/65536),(516524141/10000000000),⟨(39/32),(5/4)⟩⟩,0,11,9⟩
private theorem valid46 : (DeferredOrdinary11.table.getRow 46).map (fun r => r.p) = some p46 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p50 : TraceProfile := ⟨⟨11,7,(9935/32768),(22599/65536),(23907/65536),(-538885945/10000000000),⟨(65/64),(67/64)⟩⟩,0,11,9⟩
private theorem valid50 : (DeferredOrdinary11.table.getRow 50).map (fun r => r.p) = some p50 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p52 : TraceProfile := ⟨⟨11,7,(20171/65536),(11293/32768),(1475/4096),(-432160238/10000000000),⟨(33/32),(17/16)⟩⟩,0,11,9⟩
private theorem valid52 : (DeferredOrdinary11.table.getRow 52).map (fun r => r.p) = some p52 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p54 : TraceProfile := ⟨⟨11,7,(2559/8192),(2821/8192),(91/256),(-325945942/10000000000),⟨(67/64),(69/64)⟩⟩,0,11,9⟩
private theorem valid54 : (DeferredOrdinary11.table.getRow 54).map (fun r => r.p) = some p54 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p56 : TraceProfile := ⟨⟨11,7,(20773/65536),(11273/32768),(22995/65536),(-220313651/10000000000),⟨(17/16),(35/32)⟩⟩,0,11,9⟩
private theorem valid56 : (DeferredOrdinary11.table.getRow 56).map (fun r => r.p) = some p56 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p58 : TraceProfile := ⟨⟨11,7,(18967/65536),(22607/65536),(24849/65536),(-862354989/10000000000),⟨(31/32),1⟩⟩,0,11,9⟩
private theorem valid58 : (DeferredOrdinary11.table.getRow 58).map (fun r => r.p) = some p58 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p60 : TraceProfile := ⟨⟨11,7,(4817/16384),(11305/32768),(6133/16384),(-754040906/10000000000),⟨(63/64),(65/64)⟩⟩,0,11,9⟩
private theorem valid60 : (DeferredOrdinary11.table.getRow 60).map (fun r => r.p) = some p60 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p66 : TraceProfile := ⟨⟨11,7,(4591/16384),(2823/8192),(25493/65536),(-1080483744/10000000000),⟨(15/16),(31/32)⟩⟩,0,11,9⟩
private theorem valid66 : (DeferredOrdinary11.table.getRow 66).map (fun r => r.p) = some p66 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p68 : TraceProfile := ⟨⟨11,7,(18665/65536),(22599/65536),(12585/32768),(-971192961/10000000000),⟨(61/64),(63/64)⟩⟩,0,11,9⟩
private theorem valid68 : (DeferredOrdinary11.table.getRow 68).map (fun r => r.p) = some p68 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p70 : TraceProfile := ⟨⟨11,7,(21375/65536),(22489/65536),(5601/16384),(-8340997/10000000000),⟨(35/32),(9/8)⟩⟩,0,11,9⟩
private theorem valid70 : (DeferredOrdinary11.table.getRow 70).map (fun r => r.p) = some p70 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p72 : TraceProfile := ⟨⟨11,7,(5419/16384),(11227/32768),(11057/32768),(109137127/10000000000),⟨(71/64),(73/64)⟩⟩,0,11,9⟩
private theorem valid72 : (DeferredOrdinary11.table.getRow 72).map (fun r => r.p) = some p72 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p75 : TraceProfile := ⟨⟨11,7,(21977/65536),(1401/4096),(21827/65536),(227342722/10000000000),⟨(9/8),(37/32)⟩⟩,0,11,9⟩
private theorem valid75 : (DeferredOrdinary11.table.getRow 75).map (fun r => r.p) = some p75 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p77 : TraceProfile := ⟨⟨11,7,(15913/32768),(16537/65536),(21543/65536),(33100361/10000000000),⟨(73/64),(75/64)⟩⟩,0,11,9⟩
private theorem valid77 : (DeferredOrdinary11.table.getRow 77).map (fun r => r.p) = some p77 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p85 : TraceProfile := ⟨⟨11,7,(11139/32768),(11187/32768),(21543/65536),(345565973/10000000000),⟨(73/64),(75/64)⟩⟩,0,11,9⟩
private theorem valid85 : (DeferredOrdinary11.table.getRow 85).map (fun r => r.p) = some p85 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p89 : TraceProfile := ⟨⟨11,7,(715/2048),(2785/8192),(5247/16384),(579840051/10000000000),⟨(75/64),(77/64)⟩⟩,0,11,9⟩
private theorem valid89 : (DeferredOrdinary11.table.getRow 89).map (fun r => r.p) = some p89 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p90 : TraceProfile := ⟨⟨11,7,(23633/65536),(22147/65536),(20313/65536),(780320027/10000000000),⟨(39/32),(79/64)⟩⟩,0,11,9⟩
private theorem valid90 : (DeferredOrdinary11.table.getRow 90).map (fun r => r.p) = some p90 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p92 : TraceProfile := ⟨⟨11,7,(34191/65536),(8163/32768),(20049/65536),(513942580/10000000000),⟨(79/64),(5/4)⟩⟩,0,11,9⟩
private theorem valid92 : (DeferredOrdinary11.table.getRow 92).map (fun r => r.p) = some p92 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p94 : TraceProfile := ⟨⟨11,7,(11365/32768),(22305/65536),(21125/65536),(427136201/10000000000),⟨(75/64),(19/16)⟩⟩,0,11,9⟩
private theorem valid94 : (DeferredOrdinary11.table.getRow 94).map (fun r => r.p) = some p94 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p96 : TraceProfile := ⟨⟨11,7,(23031/65536),(22255/65536),(20851/65536),(544760783/10000000000),⟨(19/16),(77/64)⟩⟩,0,11,9⟩
private theorem valid96 : (DeferredOrdinary11.table.getRow 96).map (fun r => r.p) = some p96 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p98 : TraceProfile := ⟨⟨11,7,(33761/65536),(16369/65536),(20313/65536),(418005822/10000000000),⟨(39/32),(79/64)⟩⟩,0,11,9⟩
private theorem valid98 : (DeferredOrdinary11.table.getRow 98).map (fun r => r.p) = some p98 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p100 : TraceProfile := ⟨⟨41,25,(25303/65536),(25453/65536),(22771/65536),(-123379557/10000000000),⟨(155/128),(157/128)⟩⟩,(1415/8192),(1111/100),9⟩
private theorem valid100 : (DeferredOrdinary11.table.getRow 100).map (fun r => r.p) = some p100 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p103 : TraceProfile := ⟨⟨41,25,(6407/16384),(20387/65536),(18069/65536),(719628320/10000000000),⟨(157/128),(159/128)⟩⟩,(1415/8192),(1111/100),9⟩
private theorem valid103 : (DeferredOrdinary11.table.getRow 103).map (fun r => r.p) = some p103 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p106 : TraceProfile := ⟨⟨41,25,(24979/65536),(20489/65536),(9265/32768),(556219540/10000000000),⟨(153/128),(155/128)⟩⟩,(1415/8192),(1111/100),9⟩
private theorem valid106 : (DeferredOrdinary11.table.getRow 106).map (fun r => r.p) = some p106 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p111 : TraceProfile := ⟨⟨41,25,(12895/32768),(2545/8192),(4489/16384),(760465007/10000000000),⟨(79/64),(5/4)⟩⟩,(1415/8192),(1111/100),9⟩
private theorem valid111 : (DeferredOrdinary11.table.getRow 111).map (fun r => r.p) = some p111 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p117 : TraceProfile := ⟨⟨11,7,(10763/32768),(2809/8192),(11129/32768),(-14584389/10000000000),⟨(71/64),(9/8)⟩⟩,0,11,9⟩
private theorem valid117 : (DeferredOrdinary11.table.getRow 117).map (fun r => r.p) = some p117 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p120 : TraceProfile := ⟨⟨11,7,(22429/65536),(1397/4096),(21403/65536),(309046791/10000000000),⟨(37/32),(75/64)⟩⟩,0,11,9⟩
private theorem valid120 : (DeferredOrdinary11.table.getRow 120).map (fun r => r.p) = some p120 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p122 : TraceProfile := ⟨⟨11,7,(1383/4096),(22395/65536),(21685/65536),(192997097/10000000000),⟨(73/64),(37/32)⟩⟩,0,11,9⟩
private theorem valid122 : (DeferredOrdinary11.table.getRow 122).map (fun r => r.p) = some p122 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p124 : TraceProfile := ⟨⟨11,7,(33341/65536),(15953/65536),(20083/65536),(-193291937/10000000000),⟨(147/128),(149/128)⟩⟩,(1415/8192),11,9⟩
private theorem valid124 : (DeferredOrdinary11.table.getRow 124).map (fun r => r.p) = some p124 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p132 : TraceProfile := ⟨⟨11,7,(34243/65536),(15887/65536),(153/512),(11243584/10000000000),⟨(151/128),(153/128)⟩⟩,(1415/8192),11,9⟩
private theorem valid132 : (DeferredOrdinary11.table.getRow 132).map (fun r => r.p) = some p132 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p140 : TraceProfile := ⟨⟨11,7,(2653/8192),(22505/65536),(11275/32768),(-119200337/10000000000),⟨(35/32),(71/64)⟩⟩,0,11,9⟩
private theorem valid140 : (DeferredOrdinary11.table.getRow 140).map (fun r => r.p) = some p140 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p143 : TraceProfile := ⟨⟨11,7,(32891/65536),(15983/65536),(1271/4096),(-296527738/10000000000),⟨(145/128),(147/128)⟩⟩,(1415/8192),11,9⟩
private theorem valid143 : (DeferredOrdinary11.table.getRow 143).map (fun r => r.p) = some p143 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p152 : TraceProfile := ⟨⟨41,25,(12733/32768),(6355/16384),(5657/16384),(-80025306/10000000000),⟨(39/32),(79/64)⟩⟩,(1415/8192),(1111/100),9⟩
private theorem valid152 : (DeferredOrdinary11.table.getRow 152).map (fun r => r.p) = some p152 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p155 : TraceProfile := ⟨⟨41,25,(24655/65536),(2567/8192),(18765/65536),(500836295/10000000000),⟨(151/128),(153/128)⟩⟩,(7745/65536),(1111/100),9⟩
private theorem valid155 : (DeferredOrdinary11.table.getRow 155).map (fun r => r.p) = some p155 :=
  OrdinaryCache.profile_eq (by decide +kernel)

def treePart00 : OrdinaryCache.Index DeferredOrdinary11.table.getRow := (.join 50 (.join 27 (.join 16 (.join 8 (.join 6 (.join 1 (.one 0 p0 valid0) (.one 1 p1 valid1)) (.join 7 (.one 6 p6 valid6) (.one 7 p7 valid7))) (.join 13 (.join 9 (.one 8 p8 valid8) (.one 9 p9 valid9)) (.join 14 (.one 13 p13 valid13) (.one 14 p14 valid14)))) (.join 20 (.join 18 (.join 17 (.one 16 p16 valid16) (.one 17 p17 valid17)) (.join 19 (.one 18 p18 valid18) (.one 19 p19 valid19))) (.join 24 (.join 21 (.one 20 p20 valid20) (.one 21 p21 valid21)) (.join 25 (.one 24 p24 valid24) (.one 25 p25 valid25))))) (.join 36 (.join 31 (.join 29 (.join 28 (.one 27 p27 valid27) (.one 28 p28 valid28)) (.join 30 (.one 29 p29 valid29) (.one 30 p30 valid30))) (.join 33 (.join 32 (.one 31 p31 valid31) (.one 32 p32 valid32)) (.join 35 (.one 33 p33 valid33) (.one 35 p35 valid35)))) (.join 40 (.join 38 (.join 37 (.one 36 p36 valid36) (.one 37 p37 valid37)) (.join 39 (.one 38 p38 valid38) (.one 39 p39 valid39))) (.join 44 (.join 42 (.one 40 p40 valid40) (.one 42 p42 valid42)) (.join 46 (.one 44 p44 valid44) (.one 46 p46 valid46)))))) (.join 94 (.join 70 (.join 58 (.join 54 (.join 52 (.one 50 p50 valid50) (.one 52 p52 valid52)) (.join 56 (.one 54 p54 valid54) (.one 56 p56 valid56))) (.join 66 (.join 60 (.one 58 p58 valid58) (.one 60 p60 valid60)) (.join 68 (.one 66 p66 valid66) (.one 68 p68 valid68)))) (.join 85 (.join 75 (.join 72 (.one 70 p70 valid70) (.one 72 p72 valid72)) (.join 77 (.one 75 p75 valid75) (.one 77 p77 valid77))) (.join 90 (.join 89 (.one 85 p85 valid85) (.one 89 p89 valid89)) (.join 92 (.one 90 p90 valid90) (.one 92 p92 valid92))))) (.join 120 (.join 103 (.join 98 (.join 96 (.one 94 p94 valid94) (.one 96 p96 valid96)) (.join 100 (.one 98 p98 valid98) (.one 100 p100 valid100))) (.join 111 (.join 106 (.one 103 p103 valid103) (.one 106 p106 valid106)) (.join 117 (.one 111 p111 valid111) (.one 117 p117 valid117)))) (.join 140 (.join 124 (.join 122 (.one 120 p120 valid120) (.one 122 p122 valid122)) (.join 132 (.one 124 p124 valid124) (.one 132 p132 valid132))) (.join 152 (.join 143 (.one 140 p140 valid140) (.one 143 p143 valid143)) (.join 155 (.one 152 p152 valid152) (.one 155 p155 valid155)))))))

end Borcea.LowDegreeCover.CachedOrdinary11
