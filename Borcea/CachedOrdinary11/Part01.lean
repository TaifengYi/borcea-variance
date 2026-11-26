import Borcea.OrdinaryCache
import Borcea.DeferredOrdinary11

namespace Borcea.LowDegreeCover.CachedOrdinary11
open FiniteCells FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

private def p156 : TraceProfile := ⟨⟨11,7,(8617/16384),(15869/65536),(19461/65536),(62052609/10000000000),⟨(19/16),(77/64)⟩⟩,(1415/8192),11,9⟩
private theorem valid156 : (DeferredOrdinary11.table.getRow 156).map (fun r => r.p) = some p156 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p159 : TraceProfile := ⟨⟨11,7,(34017/65536),(497/2048),(19707/65536),(-39512315/10000000000),⟨(75/64),(19/16)⟩⟩,(1415/8192),11,9⟩
private theorem valid159 : (DeferredOrdinary11.table.getRow 159).map (fun r => r.p) = some p159 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p168 : TraceProfile := ⟨⟨11,7,(14451/65536),(10853/32768),(29923/65536),(-2529108197/10000000000),⟨(47/64),(49/64)⟩⟩,0,11,9⟩
private theorem valid168 : (DeferredOrdinary11.table.getRow 168).map (fun r => r.p) = some p168 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p169 : TraceProfile := ⟨⟨11,7,(461/2048),(21827/65536),(29571/65536),(-2416795399/10000000000),⟨(3/4),(25/32)⟩⟩,0,11,9⟩
private theorem valid169 : (DeferredOrdinary11.table.getRow 169).map (fun r => r.p) = some p169 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p171 : TraceProfile := ⟨⟨11,7,(16859/65536),(11205/32768),(27153/65536),(-1632564054/10000000000),⟨(55/64),(57/64)⟩⟩,0,11,9⟩
private theorem valid171 : (DeferredOrdinary11.table.getRow 171).map (fun r => r.p) = some p171 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p173 : TraceProfile := ⟨⟨11,7,(2145/8192),(22459/65536),(26815/65536),(-1521345825/10000000000),⟨(7/8),(29/32)⟩⟩,0,11,9⟩
private theorem valid173 : (DeferredOrdinary11.table.getRow 173).map (fun r => r.p) = some p173 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p175 : TraceProfile := ⟨⟨11,7,(17461/65536),(22501/65536),(26481/65536),(-1410646862/10000000000),⟨(57/64),(59/64)⟩⟩,0,11,9⟩
private theorem valid175 : (DeferredOrdinary11.table.getRow 175).map (fun r => r.p) = some p175 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p177 : TraceProfile := ⟨⟨11,7,(8881/32768),(22535/65536),(26149/65536),(-1300243207/10000000000),⟨(29/32),(15/16)⟩⟩,0,11,9⟩
private theorem valid177 : (DeferredOrdinary11.table.getRow 177).map (fun r => r.p) = some p177 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p179 : TraceProfile := ⟨⟨11,7,(3989/16384),(11107/32768),(14089/32768),(-1967808636/10000000000),⟨(13/16),(27/32)⟩⟩,0,11,9⟩
private theorem valid179 : (DeferredOrdinary11.table.getRow 179).map (fun r => r.p) = some p179 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p181 : TraceProfile := ⟨⟨11,7,(16257/65536),(22287/65536),(13917/32768),(-1855850641/10000000000),⟨(53/64),(55/64)⟩⟩,0,11,9⟩
private theorem valid181 : (DeferredOrdinary11.table.getRow 181).map (fun r => r.p) = some p181 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p183 : TraceProfile := ⟨⟨11,7,(7677/32768),(22039/65536),(28871/65536),(-2191807021/10000000000),⟨(25/32),(13/16)⟩⟩,0,11,9⟩
private theorem valid183 : (DeferredOrdinary11.table.getRow 183).map (fun r => r.p) = some p183 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p185 : TraceProfile := ⟨⟨11,7,(15655/65536),(22131/65536),(7131/16384),(-2079705965/10000000000),⟨(51/64),(53/64)⟩⟩,0,11,9⟩
private theorem valid185 : (DeferredOrdinary11.table.getRow 185).map (fun r => r.p) = some p185 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p187 : TraceProfile := ⟨⟨11,7,(13849/65536),(21431/65536),(30629/65536),(-2753375720/10000000000),⟨(45/64),(47/64)⟩⟩,0,11,9⟩
private theorem valid187 : (DeferredOrdinary11.table.getRow 187).map (fun r => r.p) = some p187 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p189 : TraceProfile := ⟨⟨11,7,(7075/32768),(10787/32768),(30275/65536),(-2641174406/10000000000),⟨(23/32),(3/4)⟩⟩,0,11,9⟩
private theorem valid189 : (DeferredOrdinary11.table.getRow 189).map (fun r => r.p) = some p189 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p194 : TraceProfile := ⟨⟨11,7,(8505/32768),(22435/65536),(3373/8192),(-1640195506/10000000000),⟨(7/8),(57/64)⟩⟩,0,11,9⟩
private theorem valid194 : (DeferredOrdinary11.table.getRow 194).map (fun r => r.p) = some p194 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p206 : TraceProfile := ⟨⟨11,7,(19719/65536),(5651/16384),(12031/32768),(-651298297/10000000000),⟨(65/64),(33/32)⟩⟩,0,11,9⟩
private theorem valid206 : (DeferredOrdinary11.table.getRow 206).map (fun r => r.p) = some p206 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p208 : TraceProfile := ⟨⟨11,7,(5005/16384),(22593/65536),(23753/65536),(-543715161/10000000000),⟨(33/32),(67/64)⟩⟩,0,11,9⟩
private theorem valid208 : (DeferredOrdinary11.table.getRow 208).map (fun r => r.p) = some p208 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p212 : TraceProfile := ⟨⟨11,7,(10311/32768),(11279/32768),(23145/65536),(-330342135/10000000000),⟨(17/16),(69/64)⟩⟩,0,11,9⟩
private theorem valid212 : (DeferredOrdinary11.table.getRow 212).map (fun r => r.p) = some p212 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p216 : TraceProfile := ⟨⟨41,25,(22059/65536),(10401/32768),(2593/8192),(-342643956/10000000000),⟨(135/128),(137/128)⟩⟩,(7745/65536),(1111/100),9⟩
private theorem valid216 : (DeferredOrdinary11.table.getRow 216).map (fun r => r.p) = some p216 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p219 : TraceProfile := ⟨⟨11,7,(20923/65536),(22533/65536),(11423/32768),(-224443515/10000000000),⟨(69/64),(35/32)⟩⟩,0,11,9⟩
private theorem valid219 : (DeferredOrdinary11.table.getRow 219).map (fun r => r.p) = some p219 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p222 : TraceProfile := ⟨⟨41,25,(21735/65536),(20819/65536),(21003/65536),(-450862778/10000000000),⟨(133/128),(135/128)⟩⟩,(7745/65536),(1111/100),9⟩
private theorem valid222 : (DeferredOrdinary11.table.getRow 222).map (fun r => r.p) = some p222 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p225 : TraceProfile := ⟨⟨41,25,(1399/4096),(10391/32768),(20487/65536),(-235189790/10000000000),⟨(137/128),(139/128)⟩⟩,(7745/65536),(1111/100),9⟩
private theorem valid225 : (DeferredOrdinary11.table.getRow 225).map (fun r => r.p) = some p225 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p229 : TraceProfile := ⟨⟨41,25,(11111/32768),(2599/8192),(20615/65536),(-288820467/10000000000),⟨(17/16),(69/64)⟩⟩,(7745/65536),(1111/100),9⟩
private theorem valid229 : (DeferredOrdinary11.table.getRow 229).map (fun r => r.p) = some p229 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p233 : TraceProfile := ⟨⟨11,7,(15657/32768),(16067/65536),(83/256),(-596128578/10000000000),⟨(69/64),(35/32)⟩⟩,(1415/8192),11,9⟩
private theorem valid233 : (DeferredOrdinary11.table.getRow 233).map (fun r => r.p) = some p233 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p237 : TraceProfile := ⟨⟨11,7,(9107/32768),(11287/32768),(3207/8192),(-1196438148/10000000000),⟨(15/16),(61/64)⟩⟩,0,11,9⟩
private theorem valid237 : (DeferredOrdinary11.table.getRow 237).map (fun r => r.p) = some p237 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p239 : TraceProfile := ⟨⟨11,7,(18515/65536),(353/1024),(25331/65536),(-1086608802/10000000000),⟨(61/64),(31/32)⟩⟩,0,11,9⟩
private theorem valid239 : (DeferredOrdinary11.table.getRow 239).map (fun r => r.p) = some p239 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p241 : TraceProfile := ⟨⟨11,7,(19117/65536),(22609/65536),(12345/32768),(-867991634/10000000000),⟨(63/64),1⟩⟩,0,11,9⟩
private theorem valid241 : (DeferredOrdinary11.table.getRow 241).map (fun r => r.p) = some p241 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p243 : TraceProfile := ⟨⟨11,7,(9709/32768),(22609/65536),(24375/65536),(-759397367/10000000000),⟨1,(65/64)⟩⟩,0,11,9⟩
private theorem valid243 : (DeferredOrdinary11.table.getRow 243).map (fun r => r.p) = some p243 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p247 : TraceProfile := ⟨⟨11,7,(6871/16384),(1301/4096),(3671/8192),(-2364048965/10000000000),⟨(121/128),(123/128)⟩⟩,(7745/65536),11,9⟩
private theorem valid247 : (DeferredOrdinary11.table.getRow 247).map (fun r => r.p) = some p247 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p250 : TraceProfile := ⟨⟨11,7,(28385/65536),(10419/32768),(28659/65536),(-2134230393/10000000000),⟨(125/128),(127/128)⟩⟩,(7745/65536),11,9⟩
private theorem valid250 : (DeferredOrdinary11.table.getRow 250).map (fun r => r.p) = some p250 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p256 : TraceProfile := ⟨⟨41,25,(10381/32768),(2605/8192),(21797/65536),(-731260183/10000000000),⟨(127/128),(129/128)⟩⟩,(7745/65536),(1111/100),9⟩
private theorem valid256 : (DeferredOrdinary11.table.getRow 256).map (fun r => r.p) = some p256 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p261 : TraceProfile := ⟨⟨41,25,(21411/65536),(20831/65536),(21265/65536),(-559643810/10000000000),⟨(131/128),(133/128)⟩⟩,(7745/65536),(1111/100),9⟩
private theorem valid261 : (DeferredOrdinary11.table.getRow 261).map (fun r => r.p) = some p261 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p264 : TraceProfile := ⟨⟨41,25,(83/256),(20835/65536),(21397/65536),(-605204974/10000000000),⟨(65/64),(33/32)⟩⟩,(7745/65536),(1111/100),9⟩
private theorem valid264 : (DeferredOrdinary11.table.getRow 264).map (fun r => r.p) = some p264 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p277 : TraceProfile := ⟨⟨11,7,(4055/8192),(16011/65536),(20593/65536),(-400465010/10000000000),⟨(143/128),(145/128)⟩⟩,(1415/8192),11,9⟩
private theorem valid277 : (DeferredOrdinary11.table.getRow 277).map (fun r => r.p) = some p277 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p281 : TraceProfile := ⟨⟨11,7,(15995/32768),(16035/65536),(20853/65536),(-504920580/10000000000),⟨(141/128),(143/128)⟩⟩,(1415/8192),11,9⟩
private theorem valid281 : (DeferredOrdinary11.table.getRow 281).map (fun r => r.p) = some p281 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p286 : TraceProfile := ⟨⟨11,7,(33567/65536),(7969/32768),(19957/65536),(-142030005/10000000000),⟨(37/32),(75/64)⟩⟩,(1415/8192),11,9⟩
private theorem valid286 : (DeferredOrdinary11.table.getRow 286).map (fun r => r.p) = some p286 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p289 : TraceProfile := ⟨⟨11,7,(8279/16384),(15969/65536),(20209/65536),(-244905830/10000000000),⟨(73/64),(37/32)⟩⟩,(1415/8192),11,9⟩
private theorem valid289 : (DeferredOrdinary11.table.getRow 289).map (fun r => r.p) = some p289 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p293 : TraceProfile := ⟨⟨11,7,(7941/16384),(16047/65536),(2623/8192),(-544294687/10000000000),⟨(35/32),(71/64)⟩⟩,(1415/8192),11,9⟩
private theorem valid293 : (DeferredOrdinary11.table.getRow 293).map (fun r => r.p) = some p293 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p296 : TraceProfile := ⟨⟨11,7,(32215/65536),(16023/65536),(20723/65536),(-452613736/10000000000),⟨(71/64),(9/8)⟩⟩,(1415/8192),11,9⟩
private theorem valid296 : (DeferredOrdinary11.table.getRow 296).map (fun r => r.p) = some p296 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p319 : TraceProfile := ⟨⟨11,7,(18601/32768),(15981/65536),(21413/65536),(1009140610/10000000000),⟨(85/64),(11/8)⟩⟩,0,11,9⟩
private theorem valid319 : (DeferredOrdinary11.table.getRow 319).map (fun r => r.p) = some p319 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p320 : TraceProfile := ⟨⟨11,7,(19031/32768),(15871/65536),(10433/32768),(1193996017/10000000000),⟨(87/64),(45/32)⟩⟩,0,11,9⟩
private theorem valid320 : (DeferredOrdinary11.table.getRow 320).map (fun r => r.p) = some p320 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p321 : TraceProfile := ⟨⟨11,7,(4919/8192),(7849/32768),(20073/65536),(1466810632/10000000000),⟨(45/32),(93/64)⟩⟩,0,11,9⟩
private theorem valid321 : (DeferredOrdinary11.table.getRow 321).map (fun r => r.p) = some p321 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p322 : TraceProfile := ⟨⟨11,7,(10053/16384),(15579/65536),(4891/16384),(1645662839/10000000000),⟨(23/16),(95/64)⟩⟩,0,11,9⟩
private theorem valid322 : (DeferredOrdinary11.table.getRow 322).map (fun r => r.p) = some p322 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p323 : TraceProfile := ⟨⟨11,7,(41503/65536),(15395/65536),(18829/65536),(1909792286/10000000000),⟨(95/64),(49/32)⟩⟩,0,11,9⟩
private theorem valid323 : (DeferredOrdinary11.table.getRow 323).map (fun r => r.p) = some p323 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p324 : TraceProfile := ⟨⟨11,7,(42363/65536),(7635/32768),(18357/65536),(2082851927/10000000000),⟨(97/64),(25/16)⟩⟩,0,11,9⟩
private theorem valid324 : (DeferredOrdinary11.table.getRow 324).map (fun r => r.p) = some p324 :=
  OrdinaryCache.profile_eq (by decide +kernel)

private def p325 : TraceProfile := ⟨⟨11,7,(8763/16384),(16235/65536),(4883/16384),(833914362/10000000000),⟨(5/4),(83/64)⟩⟩,0,11,9⟩
private theorem valid325 : (DeferredOrdinary11.table.getRow 325).map (fun r => r.p) = some p325 :=
  OrdinaryCache.profile_eq (by decide +kernel)

def treePart01 : OrdinaryCache.Index DeferredOrdinary11.table.getRow := (.join 233 (.join 185 (.join 173 (.join 168 (.join 159 (.one 156 p156 valid156) (.one 159 p159 valid159)) (.join 169 (.one 168 p168 valid168) (.join 171 (.one 169 p169 valid169) (.one 171 p171 valid171)))) (.join 179 (.join 175 (.one 173 p173 valid173) (.join 177 (.one 175 p175 valid175) (.one 177 p177 valid177))) (.join 181 (.one 179 p179 valid179) (.join 183 (.one 181 p181 valid181) (.one 183 p183 valid183))))) (.join 212 (.join 194 (.join 187 (.one 185 p185 valid185) (.join 189 (.one 187 p187 valid187) (.one 189 p189 valid189))) (.join 206 (.one 194 p194 valid194) (.join 208 (.one 206 p206 valid206) (.one 208 p208 valid208)))) (.join 222 (.join 216 (.one 212 p212 valid212) (.join 219 (.one 216 p216 valid216) (.one 219 p219 valid219))) (.join 225 (.one 222 p222 valid222) (.join 229 (.one 225 p225 valid225) (.one 229 p229 valid229)))))) (.join 281 (.join 247 (.join 239 (.join 237 (.one 233 p233 valid233) (.one 237 p237 valid237)) (.join 241 (.one 239 p239 valid239) (.join 243 (.one 241 p241 valid241) (.one 243 p243 valid243)))) (.join 261 (.join 250 (.one 247 p247 valid247) (.join 256 (.one 250 p250 valid250) (.one 256 p256 valid256))) (.join 264 (.one 261 p261 valid261) (.join 277 (.one 264 p264 valid264) (.one 277 p277 valid277))))) (.join 320 (.join 293 (.join 286 (.one 281 p281 valid281) (.join 289 (.one 286 p286 valid286) (.one 289 p289 valid289))) (.join 296 (.one 293 p293 valid293) (.join 319 (.one 296 p296 valid296) (.one 319 p319 valid319)))) (.join 323 (.join 321 (.one 320 p320 valid320) (.join 322 (.one 321 p321 valid321) (.one 322 p322 valid322))) (.join 324 (.one 323 p323 valid323) (.join 325 (.one 324 p324 valid324) (.one 325 p325 valid325)))))))

end Borcea.LowDegreeCover.CachedOrdinary11
