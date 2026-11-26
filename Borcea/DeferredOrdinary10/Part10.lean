import Borcea.DeferredOrdinary10.Core

namespace Borcea.LowDegreeCover.DeferredOrdinary10
open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false


private def p1243 : TraceProfile := ⟨⟨11, 7, (114993/65536), (10005/32768), (527/4096), (4974483738/10000000000), ⟨(355/128), (179/64)⟩⟩, 0, 10, 8⟩
private def cover1243 : RadialCover := (.guarded ⟨(48719/65536), (10418415/2097152), ⟨(355/128), (17295245/8388608), (11075243/4194304)⟩, ⟨(355/64), (17295245/4194304), (2507777/8388608)⟩⟩ (.ends ⟨(56684079/16777216), (20425785/16777216), (18870875/16777216), (1050429/8388608), (11133195/16777216)⟩ ⟨(56684079/16777216), (20425785/16777216), (7763935/8388608), (-8388607/8388608), 0⟩))
private theorem checked1243 : OrdinaryEvidence p1243 domain :=
  .angular cover1243 (RadialCover.of_fast (by decide +kernel))
private def row1243 : Option (OrdinaryRow domain) :=
  some ⟨p1243,checked1243⟩


private def p1245 : TraceProfile := ⟨⟨11, 7, (57819/32768), (19923/65536), (261/2048), (5028263909/10000000000), ⟨(357/128), (45/16)⟩⟩, 0, 10, 8⟩
private def cover1245 : RadialCover := (.split (.guarded ⟨(98309/131072), (42043195/8388608), ⟨(357/128), (35096313/16777216), (43912929/16777216)⟩, ⟨(357/64), (35096313/8388608), (2485811/8388608)⟩⟩ (.ends ⟨(28411189/8388608), (5116667/4194304), (18845679/16777216), (1011937/8388608), (11015323/16777216)⟩ ⟨(28411189/8388608), (5116667/4194304), (15499569/16777216), (-8388607/8388608), 0⟩)) (.empty ⟨1, (42043195/8388608), ⟨(45/16), (2988441/131072), (232101949/2097152)⟩, ⟨(45/8), (2988441/131072), (27867649/8388608)⟩⟩))
private theorem checked1245 : OrdinaryEvidence p1245 domain :=
  .angular cover1245 (RadialCover.of_fast (by decide +kernel))
private def row1245 : Option (OrdinaryRow domain) :=
  some ⟨p1245,checked1245⟩


private def p1247 : TraceProfile := ⟨⟨11, 7, (116605/65536), (19795/65536), (8235/65536), (5108479553/10000000000), ⟨(45/16), (363/128)⟩⟩, 0, 10, 8⟩
private def cover1247 : RadialCover := (.guarded ⟨(49785/65536), (42599719/8388608), ⟨(45/16), (2240325/1048576), (21664629/8388608)⟩, ⟨(45/8), (2240325/524288), (4905541/16777216)⟩⟩ (.ends ⟨(57640957/16777216), (20706635/16777216), (4708177/4194304), (52763/524288), (2713799/4194304)⟩ ⟨(28618637/8388608), (5147181/4194304), (7752273/8388608), (-8388607/8388608), 0⟩))
private theorem checked1247 : OrdinaryEvidence p1247 domain :=
  .angular cover1247 (RadialCover.of_fast (by decide +kernel))
private def row1247 : Option (OrdinaryRow domain) :=
  some ⟨p1247,checked1247⟩


private def p1249 : TraceProfile := ⟨⟨11, 7, (117251/65536), (9855/32768), (8159/65536), (5157604264/10000000000), ⟨(181/64), (365/128)⟩⟩, 0, 10, 8⟩
private def cover1249 : RadialCover := (.split (.split (.guarded ⟨(100383/131072), (42972211/8388608), ⟨(181/64), (18169323/8388608), (42937903/16777216)⟩, ⟨(181/32), (18169323/4194304), (2430617/8388608)⟩⟩ (.ends ⟨(14501465/4194304), (10406255/8388608), (9408401/8388608), (765261/8388608), (10742857/16777216)⟩ ⟨(57647031/16777216), (20708403/16777216), (15538179/16777216), (-8388607/8388608), 0⟩)) (.empty ⟨1, (42972211/8388608), ⟨(365/128), (3067083/262144), (258001707/8388608)⟩, ⟨(365/64), (3067083/262144), (10666729/16777216)⟩⟩)) (.empty ⟨1, (42972211/8388608), ⟨(365/128), (2988441/131072), (231389535/2097152)⟩, ⟨(365/64), (2988441/131072), (55337417/16777216)⟩⟩))
private theorem checked1249 : OrdinaryEvidence p1249 domain :=
  .angular cover1249 (RadialCover.of_fast (by decide +kernel))
private def row1249 : Option (OrdinaryRow domain) :=
  some ⟨p1249,checked1249⟩


private def p1251 : TraceProfile := ⟨⟨11, 7, (59109/32768), (153/512), (851/8192), (5325939966/10000000000), ⟨(365/128), (23/8)⟩⟩, 0, 10, 8⟩
private def cover1251 : RadialCover := (.split (.split (.split (.split (.guarded ⟨(103063/131072), (43533157/8388608), ⟨(365/128), (37617995/16777216), (10213169/4194304)⟩, ⟨(365/64), (3538935/1048576), (4981733/16777216)⟩⟩ (.ends ⟨(3538935/1048576), (20407685/16777216), (4662289/4194304), (1769947/16777216), (5153847/8388608)⟩ ⟨(3538935/1048576), (20407685/16777216), (15195487/16777216), (-8388607/8388608), 0⟩)) (.guarded ⟨(107229/131072), (43533157/8388608), ⟨(365/128), (3538935/1048576), (47647723/16777216)⟩, ⟨(365/64), (39138585/8388608), (2066161/8388608)⟩⟩ (.ends ⟨(60277599/16777216), (2682129/2097152), (4652797/4194304), (-260779/8388608), (9643691/16777216)⟩ ⟨(29646811/8388608), (5295225/4194304), (15807491/16777216), (-8388607/8388608), 0⟩))) (.empty ⟨1, (43533157/8388608), ⟨(23/8), (3224367/524288), (27056773/4194304)⟩, ⟨(23/4), (3224367/524288), (37859/4194304)⟩⟩)) (.empty ⟨1, (43533157/8388608), ⟨(23/8), (3067083/262144), (16058039/524288)⟩, ⟨(23/4), (3067083/262144), (164625/262144)⟩⟩)) (.empty ⟨1, (43533157/8388608), ⟨(23/8), (2988441/131072), (230962469/2097152)⟩, ⟨(23/4), (2988441/131072), (55099187/16777216)⟩⟩))
private theorem checked1251 : OrdinaryEvidence p1251 domain :=
  .angular cover1251 (RadialCover.of_fast (by decide +kernel))
private def row1251 : Option (OrdinaryRow domain) :=
  some ⟨p1251,checked1251⟩


private def p1253 : TraceProfile := ⟨⟨11, 7, (118863/65536), (19501/65536), (6745/65536), (5366466964/10000000000), ⟨(367/128), (185/64)⟩⟩, 0, 10, 8⟩
private def cover1253 : RadialCover := (.split (.split (.split (.split (.guarded ⟨(103969/131072), (87817177/16777216), ⟨(367/128), (38156623/16777216), (40276109/16777216)⟩, ⟨(367/64), (3538935/1048576), (4959923/16777216)⟩⟩ (.ends ⟨(3538935/1048576), (20407685/16777216), (18609933/16777216), (1733673/16777216), (2540383/4194304)⟩ ⟨(3538935/1048576), (20407685/16777216), (15126723/16777216), (-8388607/8388608), 0⟩)) (.guarded ⟨(53831/65536), (87817177/16777216), ⟨(367/128), (3538935/1048576), (5880393/2097152)⟩, ⟨(367/64), (19755977/4194304), (2057117/8388608)⟩⟩ (.ends ⟨(15142287/4194304), (336531/262144), (18602535/16777216), (-152225/4194304), (9562721/16777216)⟩ ⟨(1862387/524288), (21266349/16777216), (3953943/4194304), (-8388607/8388608), 0⟩))) (.empty ⟨1, (87817177/16777216), ⟨(185/64), (3224367/524288), (26854197/4194304)⟩, ⟨(185/32), (3224367/524288), (8329/1048576)⟩⟩)) (.empty ⟨1, (87817177/16777216), ⟨(185/64), (3067083/262144), (256214139/8388608)⟩, ⟨(185/32), (3067083/262144), (5224587/8388608)⟩⟩)) (.empty ⟨1, (87817177/16777216), ⟨(185/64), (2988441/131072), (922711671/8388608)⟩, ⟨(185/32), (2988441/131072), (27470287/8388608)⟩⟩))
private theorem checked1253 : OrdinaryEvidence p1253 domain :=
  .angular cover1253 (RadialCover.of_fast (by decide +kernel))
private def row1253 : Option (OrdinaryRow domain) :=
  some ⟨p1253,checked1253⟩


private def p1255 : TraceProfile := ⟨⟨11, 7, (119831/65536), (19377/65536), (1663/16384), (5427584575/10000000000), ⟨(185/64), (373/128)⟩⟩, 0, 10, 8⟩
private def cover1255 : RadialCover := (.split (.split (.split (.split (.guarded ⟨(6581/8192), (88947861/16777216), ⟨(185/64), (1217485/524288), (39390785/16777216)⟩, ⟨(185/32), (3538935/1048576), (4929381/16777216)⟩⟩ (.ends ⟨(3538935/1048576), (20407685/16777216), (18549975/16777216), (210519/2097152), (9940603/16777216)⟩ ⟨(3538935/1048576), (20407685/16777216), (15019923/16777216), (-8388607/8388608), 0⟩)) (.guarded ⟨(6769/8192), (88947861/16777216), ⟨(185/64), (3538935/1048576), (46139531/16777216)⟩, ⟨(185/32), (1252265/262144), (4085759/16777216)⟩⟩ (.ends ⟨(61023291/16777216), (21663309/16777216), (18589901/16777216), (-373857/8388608), (9440193/16777216)⟩ ⟨(60083233/16777216), (21402847/16777216), (15834763/16777216), (-8388607/8388608), 0⟩))) (.empty ⟨1, (88947861/16777216), ⟨(373/128), (3224367/524288), (106205491/16777216)⟩, ⟨(373/64), (3224367/524288), (26907/4194304)⟩⟩)) (.empty ⟨1, (88947861/16777216), ⟨(373/128), (3067083/262144), (510287539/16777216)⟩, ⟨(373/64), (3067083/262144), (10319425/16777216)⟩⟩)) (.empty ⟨1, (88947861/16777216), ⟨(373/128), (2988441/131072), (1842010641/16777216)⟩, ⟨(373/64), (2988441/131072), (54702967/16777216)⟩⟩))
private theorem checked1255 : OrdinaryEvidence p1255 domain :=
  .angular cover1255 (RadialCover.of_fast (by decide +kernel))
private def row1255 : Option (OrdinaryRow domain) :=
  some ⟨p1255,checked1255⟩


private def p1257 : TraceProfile := ⟨⟨11, 7, (30119/16384), (19295/65536), (6591/65536), (5468616546/10000000000), ⟨(93/32), (375/128)⟩⟩, 0, 10, 8⟩
private def cover1257 : RadialCover := (.split (.split (.split (.split (.guarded ⟨(106161/131072), (11213071/2097152), ⟨(93/32), (9872973/4194304), (38785773/16777216)⟩, ⟨(93/16), (3538935/1048576), (1227591/4194304)⟩⟩ (.ends ⟨(3538935/1048576), (20407685/16777216), (9254579/8388608), (1654251/16777216), (9792003/16777216)⟩ ⟨(3538935/1048576), (20407685/16777216), (7473053/8388608), (-8388607/8388608), 0⟩)) (.guarded ⟨(54363/65536), (11213071/2097152), ⟨(93/32), (3538935/1048576), (45540935/16777216)⟩, ⟨(93/16), (5055759/1048576), (2033007/8388608)⟩⟩ (.ends ⟨(61419031/16777216), (1360735/1048576), (2323195/2097152), (-877201/16777216), (1169629/2097152)⟩ ⟨(60397209/16777216), (21490291/16777216), (15845217/16777216), (-8388607/8388608), 0⟩))) (.empty ⟨1, (11213071/2097152), ⟨(375/128), (3224367/524288), (52700369/8388608)⟩, ⟨(375/64), (3224367/524288), (91669/16777216)⟩⟩)) (.empty ⟨1, (11213071/2097152), ⟨(375/128), (3067083/262144), (254431095/8388608)⟩, ⟨(375/64), (3067083/262144), (5116627/8388608)⟩⟩)) (.empty ⟨1, (11213071/2097152), ⟨(375/128), (2988441/131072), (1839736783/16777216)⟩, ⟨(375/64), (2988441/131072), (27272385/8388608)⟩⟩))
private theorem checked1257 : OrdinaryEvidence p1257 domain :=
  .angular cover1257 (RadialCover.of_fast (by decide +kernel))
private def row1257 : Option (OrdinaryRow domain) :=
  some ⟨p1257,checked1257⟩


private def p1259 : TraceProfile := ⟨⟨11, 7, (30361/16384), (19173/65536), (6501/65536), (5530280046/10000000000), ⟨(375/128), (189/64)⟩⟩, 0, 10, 8⟩
private def cover1259 : RadialCover := (.split (.split (.split (.split (.guarded ⟨(107429/131072), (45421997/8388608), ⟨(375/128), (40285875/16777216), (4732127/2097152)⟩, ⟨(375/64), (3538935/1048576), (4883919/16777216)⟩⟩ (.ends ⟨(3538935/1048576), (20407685/16777216), (576457/524288), (201793/2097152), (4783617/8388608)⟩ ⟨(3538935/1048576), (20407685/16777216), (14831107/16777216), (-8388607/8388608), 0⟩)) (.guarded ⟨(109351/131072), (45421997/8388608), ⟨(375/128), (3538935/1048576), (44647561/16777216)⟩, ⟨(375/64), (41006625/8388608), (4035141/16777216)⟩⟩ (.ends ⟨(7730409/2097152), (21887247/16777216), (2321349/2097152), (-1006649/16777216), (4616625/8388608)⟩ ⟨(7606419/2097152), (21615971/16777216), (15857453/16777216), (-8388607/8388608), 0⟩))) (.empty ⟨1, (45421997/8388608), ⟨(189/64), (3224367/524288), (26049447/4194304)⟩, ⟨(189/32), (3224367/524288), (69531/16777216)⟩⟩)) (.empty ⟨1, (45421997/8388608), ⟨(189/64), (3067083/262144), (506726887/16777216)⟩, ⟨(189/32), (3067083/262144), (5052245/8388608)⟩⟩)) (.empty ⟨1, (45421997/8388608), ⟨(189/64), (2988441/131072), (1836327911/16777216)⟩, ⟨(189/32), (2988441/131072), (13576947/4194304)⟩⟩))
private theorem checked1259 : OrdinaryEvidence p1259 domain :=
  .angular cover1259 (RadialCover.of_fast (by decide +kernel))
private def row1259 : Option (OrdinaryRow domain) :=
  some ⟨p1259,checked1259⟩


private def p1261 : TraceProfile := ⟨⟨11, 7, (122089/65536), (19093/65536), (3221/32768), (5571577984/10000000000), ⟨(377/128), (95/32)⟩⟩, 0, 10, 8⟩
private def cover1261 : RadialCover := (.split (.split (.split (.split (.guarded ⟨(54127/65536), (5725407/1048576), ⟨(377/128), (20405879/8388608), (2326565/1048576)⟩, ⟨(377/64), (3538935/1048576), (4867771/16777216)⟩⟩ (.ends ⟨(3538935/1048576), (20407685/16777216), (18404077/16777216), (1591339/16777216), (4708159/8388608)⟩ ⟨(3538935/1048576), (20407685/16777216), (14751359/16777216), (-8388607/8388608), 0⟩)) (.guarded ⟨(54881/65536), (5725407/1048576), ⟨(377/128), (3538935/1048576), (44055663/16777216)⟩, ⟨(377/64), (20690137/4194304), (250861/1048576)⟩⟩ (.ends ⟨(3889033/1048576), (21990359/16777216), (18565295/16777216), (-566149/8388608), (9148905/16777216)⟩ ⟨(61142901/16777216), (10848081/8388608), (7931669/8388608), (-8388607/8388608), 0⟩))) (.empty ⟨1, (5725407/1048576), ⟨(95/32), (3224367/524288), (51699307/8388608)⟩, ⟨(95/16), (3224367/524288), (28023/8388608)⟩⟩)) (.empty ⟨1, (5725407/1048576), ⟨(95/32), (3067083/262144), (252652583/8388608)⟩, ⟨(95/16), (3067083/262144), (5009489/8388608)⟩⟩)) (.empty ⟨1, (5725407/1048576), ⟨(95/32), (2988441/131072), (57314269/524288)⟩, ⟨(95/16), (2988441/131072), (6768751/2097152)⟩⟩))
private theorem checked1261 : OrdinaryEvidence p1261 domain :=
  .angular cover1261 (RadialCover.of_fast (by decide +kernel))
private def row1261 : Option (OrdinaryRow domain) :=
  some ⟨p1261,checked1261⟩


private def p1263 : TraceProfile := ⟨⟨11, 7, (123057/65536), (18973/65536), (6355/65536), (5633815191/10000000000), ⟨(95/32), (383/128)⟩⟩, 0, 10, 8⟩
private def cover1263 : RadialCover := (.split (.split (.split (.split (.guarded ⟨(109465/131072), (92754629/16777216), ⟨(95/32), (10399175/4194304), (9063555/4194304)⟩, ⟨(95/16), (3538935/1048576), (4845483/16777216)⟩⟩ (.ends ⟨(3538935/1048576), (20407685/16777216), (9169351/8388608), (1561785/16777216), (574233/1048576)⟩ ⟨(3538935/1048576), (20407685/16777216), (14626661/16777216), (-8388607/8388608), 0⟩)) (.guarded ⟨(55185/65536), (92754629/16777216), ⟨(95/32), (3538935/1048576), (43173651/16777216)⟩, ⟨(95/16), (5242575/1048576), (3980571/16777216)⟩⟩ (.ends ⟨(62661851/16777216), (22107859/16777216), (18550391/16777216), (-1269189/16777216), (2255881/4194304)⟩ ⟨(7702609/2097152), (5456701/4194304), (3970057/4194304), (-8388607/8388608), 0⟩))) (.empty ⟨1, (92754629/16777216), ⟨(383/128), (3224367/524288), (51102027/8388608)⟩, ⟨(383/64), (3224367/524288), (9471/4194304)⟩⟩)) (.empty ⟨1, (92754629/16777216), ⟨(383/128), (3067083/262144), (251587655/8388608)⟩, ⟨(383/64), (3067083/262144), (9891205/16777216)⟩⟩)) (.empty ⟨1, (92754629/16777216), ⟨(383/128), (2988441/131072), (915325785/8388608)⟩, ⟨(383/64), (2988441/131072), (13478413/4194304)⟩⟩))
private theorem checked1263 : OrdinaryEvidence p1263 domain :=
  .angular cover1263 (RadialCover.of_fast (by decide +kernel))
private def row1263 : Option (OrdinaryRow domain) :=
  some ⟨p1263,checked1263⟩


private def p1265 : TraceProfile := ⟨⟨11, 7, (61851/32768), (9447/32768), (3149/32768), (5675367309/10000000000), ⟨(191/64), (385/128)⟩⟩, 0, 10, 8⟩
private def cover1265 : RadialCover := (.split (.split (.split (.split (.guarded ⟨(110253/131072), (93522925/16777216), ⟨(191/64), (21058323/8388608), (35594255/16777216)⟩, ⟨(191/32), (3538935/1048576), (2416047/8388608)⟩⟩ (.ends ⟨(3538935/1048576), (20407685/16777216), (142923/131072), (1545905/16777216), (4517097/8388608)⟩ ⟨(3538935/1048576), (20407685/16777216), (7269921/8388608), (-8388607/8388608), 0⟩)) (.guarded ⟨(55385/65536), (93522925/16777216), ⟨(191/64), (3538935/1048576), (5323649/2097152)⟩, ⟨(191/32), (10578535/2097152), (989407/4194304)⟩⟩ (.ends ⟨(62980499/16777216), (11096479/8388608), (9270731/8388608), (-1371993/16777216), (8938983/16777216)⟩ ⟨(30981441/8388608), (1369979/1048576), (7948023/8388608), (-8388607/8388608), 0⟩))) (.empty ⟨1, (93522925/16777216), ⟨(385/128), (3224367/524288), (101410489/16777216)⟩, ⟨(385/64), (3224367/524288), (13637/8388608)⟩⟩)) (.empty ⟨1, (93522925/16777216), ⟨(385/128), (3067083/262144), (62719653/2097152)⟩, ⟨(385/64), (3067083/262144), (9806355/16777216)⟩⟩)) (.empty ⟨1, (93522925/16777216), ⟨(385/128), (2988441/131072), (1828382823/16777216)⟩, ⟨(385/64), (2988441/131072), (26878145/8388608)⟩⟩))
private theorem checked1265 : OrdinaryEvidence p1265 domain :=
  .angular cover1265 (RadialCover.of_fast (by decide +kernel))
private def row1265 : Option (OrdinaryRow domain) :=
  some ⟨p1265,checked1265⟩


private def p1266 : TraceProfile := ⟨⟨11, 7, (20793/32768), (6523/32768), (3073/32768), (9979035402/10000000000), ⟨(25/8), (203/64)⟩⟩, 0, 10, 8⟩
private def pos1266 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (417243/524288), false⟩) (.split (.terminal ⟨(989605/262144), (1392941/1048576), (975515/1048576), false⟩) (.terminal ⟨(4994327/1048576), (1636691/1048576), (140063/131072), false⟩))) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1225589/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (356079/262144), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1604429/1048576), false⟩))
private def neg1266 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (1296539/1048576), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (1370017/1048576), true⟩)) (.terminal ⟨(3656421/1048576), (654863/524288), (343345/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (360363/262144), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1541347/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (834733/524288), true⟩))
private theorem checked1266 : OrdinaryEvidence p1266 domain :=
  .rays pos1266 neg1266 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row1266 : Option (OrdinaryRow domain) :=
  some ⟨p1266,checked1266⟩


private def p1267 : TraceProfile := ⟨⟨11, 7, (20793/32768), (12941/65536), (6041/65536), (10092152838/10000000000), ⟨(101/32), (205/64)⟩⟩, 0, 10, 8⟩
private def pos1267 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (814707/1048576), false⟩) (.split (.terminal ⟨(998549/262144), (175297/131072), (976177/1048576), false⟩) (.terminal ⟨(4994327/1048576), (1636691/1048576), (1117333/1048576), false⟩))) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1223745/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1423569/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (50127/32768), false⟩))
private def neg1267 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (324461/262144), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (342739/262144), true⟩)) (.terminal ⟨(1855467/524288), (331311/262144), (343959/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (45067/32768), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1541811/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (834877/524288), true⟩))
private theorem checked1267 : OrdinaryEvidence p1267 domain :=
  .rays pos1267 neg1267 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row1267 : Option (OrdinaryRow domain) :=
  some ⟨p1267,checked1267⟩


private def p1268 : TraceProfile := ⟨⟨11, 7, (20793/32768), (12787/65536), (23/256), (10259607107/10000000000), ⟨(205/64), (13/4)⟩⟩, 0, 10, 8⟩
private def pos1268 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (778243/1048576), false⟩) (.terminal ⟨(4048019/1048576), (1416411/1048576), (488599/524288), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1220947/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1422445/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (400879/262144), false⟩))
private def neg1268 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (1299789/1048576), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (1372357/1048576), true⟩)) (.terminal ⟨(948695/262144), (21073/16384), (689765/524288), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (360795/262144), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1542505/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (208773/131072), true⟩))
private theorem checked1268 : OrdinaryEvidence p1268 domain :=
  .rays pos1268 neg1268 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row1268 : Option (OrdinaryRow domain) :=
  some ⟨p1268,checked1268⟩


private def p1269 : TraceProfile := ⟨⟨11, 7, (20793/32768), (12685/65536), (5789/65536), (10369909421/10000000000), ⟨(207/64), (105/32)⟩⟩, 0, 10, 8⟩
private def pos1269 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (746635/1048576), false⟩) (.split (.terminal ⟨(2042085/524288), (712867/524288), (488967/524288), false⟩) (.terminal ⟨(4994327/1048576), (1636691/1048576), (1109161/1048576), false⟩))) (.terminal ⟨(6450703/1048576), (1905007/1048576), (304765/262144), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1421693/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (801575/524288), false⟩))
private def neg1269 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (1301075/1048576), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (1373287/1048576), true⟩)) (.terminal ⟨(481391/131072), (42629/32768), (345493/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1443867/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (771483/524288), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1670471/1048576), true⟩))
private theorem checked1269 : OrdinaryEvidence p1269 domain :=
  .rays pos1269 neg1269 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row1269 : Option (OrdinaryRow domain) :=
  some ⟨p1269,checked1269⟩


private def p1270 : TraceProfile := ⟨⟨11, 7, (20793/32768), (1567/8192), (1411/16384), (10533144517/10000000000), ⟨(105/32), (213/64)⟩⟩, 0, 10, 8⟩
private def pos1270 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (675255/1048576), false⟩) (.terminal ⟨(4138515/1048576), (1439595/1048576), (489529/524288), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (304049/262144), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (88785/65536), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1602599/1048576), false⟩))
private def neg1270 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (1302991/1048576), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (687337/524288), true⟩)) (.terminal ⟨(1968125/524288), (346763/262144), (346401/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1444895/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1543657/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (417725/262144), true⟩))
private theorem checked1270 : OrdinaryEvidence p1270 domain :=
  .rays pos1270 neg1270 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row1270 : Option (OrdinaryRow domain) :=
  some ⟨p1270,checked1270⟩


private def p1271 : TraceProfile := ⟨⟨11, 7, (20793/32768), (6219/32768), (5551/65536), (10640541317/10000000000), ⟨(53/16), (215/64)⟩⟩, 0, 10, 8⟩
private def pos1271 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (573711/1048576), false⟩) (.terminal ⟨(4174375/1048576), (1448641/1048576), (979723/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (151783/131072), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1419801/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (200279/131072), false⟩))
private def neg1271 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (1304259/1048576), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (687797/524288), true⟩)) (.terminal ⟨(1996635/524288), (1402133/1048576), (43375/32768), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (722789/524288), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1544117/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (835593/524288), true⟩))
private theorem checked1271 : OrdinaryEvidence p1271 domain :=
  .rays pos1271 neg1271 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row1271 : Option (OrdinaryRow domain) :=
  some ⟨p1271,checked1271⟩


private def p1272 : TraceProfile := ⟨⟨11, 7, (20793/32768), (12293/65536), (5415/65536), (10802224189/10000000000), ⟨(215/64), (109/32)⟩⟩, 0, 10, 8⟩
private def pos1272 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (641847/1048576), true⟩) (.terminal ⟨(4228507/1048576), (182769/131072), (980789/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1211331/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1418659/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1601679/1048576), false⟩))
private def neg1272 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (1306147/1048576), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (172121/131072), true⟩)) (.terminal ⟨(4078743/1048576), (356085/262144), (347887/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1446599/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (386201/262144), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (835807/524288), true⟩))
private theorem checked1272 : OrdinaryEvidence p1272 domain :=
  .rays pos1272 neg1272 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row1272 : Option (OrdinaryRow domain) :=
  some ⟨p1272,checked1272⟩


private def p1273 : TraceProfile := ⟨⟨11, 7, (20793/32768), (12199/65536), (5327/65536), (10908033923/10000000000), ⟨(217/64), (55/16)⟩⟩, 0, 10, 8⟩
private def pos1273 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (353579/524288), true⟩) (.terminal ⟨(4265095/1048576), (735593/524288), (490801/524288), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (151169/131072), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1417895/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1601311/1048576), false⟩))
private def neg1273 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (326849/262144), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (1377879/1048576), true⟩)) (.terminal ⟨(1034127/262144), (719543/524288), (87119/65536), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1447277/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (772631/524288), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1671899/1048576), true⟩))
private theorem checked1273 : OrdinaryEvidence p1273 domain :=
  .rays pos1273 neg1273 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row1273 : Option (OrdinaryRow domain) :=
  some ⟨p1273,checked1273⟩


private def p1274 : TraceProfile := ⟨⟨11, 7, (20793/32768), (12059/65536), (5199/65536), (11063075039/10000000000), ⟨(55/16), (223/64)⟩⟩, 0, 10, 8⟩
private def pos1274 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(269973/65536), (1484493/1048576), (122841/131072), false⟩) (.terminal ⟨(6450703/1048576), (1905007/1048576), (603173/524288), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1416743/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (400189/262144), false⟩))
private def neg1274 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (1309257/1048576), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (689619/524288), true⟩)) (.terminal ⟨(4222437/1048576), (1460645/1048576), (1397375/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (724145/524288), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (772973/524288), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (836163/524288), true⟩))
private theorem checked1274 : OrdinaryEvidence p1274 domain :=
  .rays pos1274 neg1274 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row1274 : Option (OrdinaryRow domain) :=
  some ⟨p1274,checked1274⟩


private def p1275 : TraceProfile := ⟨⟨11, 7, (20793/32768), (187/1024), (1279/16384), (11164974285/10000000000), ⟨(111/32), (225/64)⟩⟩, 0, 10, 8⟩
private def pos1275 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(4354737/1048576), (373249/262144), (983233/1048576), false⟩) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1204317/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1415973/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (800193/524288), false⟩))
private def neg1275 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(2083543/1048576), (719991/1048576), (334045/262144), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (1380141/1048576), true⟩)) (.terminal ⟨(2140839/524288), (1475255/1048576), (699855/524288), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (362241/262144), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (773201/524288), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (836305/524288), true⟩))
private theorem checked1275 : OrdinaryEvidence p1275 domain :=
  .rays pos1275 neg1275 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row1275 : Option (OrdinaryRow domain) :=
  some ⟨p1275,checked1275⟩


def rowsPart10 (id : ℕ) : Option (OrdinaryRow domain) :=
  (if id<1265 then (if id<1253 then (if id<1247 then (if id<1245 then (if id=1243 then row1243 else none) else (if id=1245 then row1245 else none)) else (if id<1249 then (if id=1247 then row1247 else none) else (if id<1251 then (if id=1249 then row1249 else none) else (if id=1251 then row1251 else none)))) else (if id<1259 then (if id<1255 then (if id=1253 then row1253 else none) else (if id<1257 then (if id=1255 then row1255 else none) else (if id=1257 then row1257 else none))) else (if id<1261 then (if id=1259 then row1259 else none) else (if id<1263 then (if id=1261 then row1261 else none) else (if id=1263 then row1263 else none))))) else (if id<1270 then (if id<1267 then (if id<1266 then (if id=1265 then row1265 else none) else (if id=1266 then row1266 else none)) else (if id<1268 then (if id=1267 then row1267 else none) else (if id<1269 then (if id=1268 then row1268 else none) else (if id=1269 then row1269 else none)))) else (if id<1273 then (if id<1271 then (if id=1270 then row1270 else none) else (if id<1272 then (if id=1271 then row1271 else none) else (if id=1272 then row1272 else none))) else (if id<1274 then (if id=1273 then row1273 else none) else (if id<1275 then (if id=1274 then row1274 else none) else (if id=1275 then row1275 else none))))))

end Borcea.LowDegreeCover.DeferredOrdinary10
