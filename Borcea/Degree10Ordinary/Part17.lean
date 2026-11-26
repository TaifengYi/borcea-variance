import Borcea.OrdinaryRowData

namespace Borcea.LowDegreeCover.Degree10Ordinary

open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def p1266 : TraceProfile := ⟨⟨11, 7, (20793/32768), (6523/32768), (3073/32768), (9979035402/10000000000), ⟨(25/8), (203/64)⟩⟩, 0, 10, 8⟩
private def pos1266 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (417243/524288), false⟩) (.split (.terminal ⟨(989605/262144), (1392941/1048576), (975515/1048576), false⟩) (.terminal ⟨(4994327/1048576), (1636691/1048576), (140063/131072), false⟩))) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1225589/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (356079/262144), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1604429/1048576), false⟩))
private def neg1266 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (1296539/1048576), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (1370017/1048576), true⟩)) (.terminal ⟨(3656421/1048576), (654863/524288), (343345/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (360363/262144), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1541347/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (834733/524288), true⟩))
private theorem checked1266 : OrdinaryEvidence p1266 ⟨(5404237089472517/9007199254740992), 45⟩ :=
  .rays pos1266 neg1266 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1267 : TraceProfile := ⟨⟨11, 7, (20793/32768), (12941/65536), (6041/65536), (10092152838/10000000000), ⟨(101/32), (205/64)⟩⟩, 0, 10, 8⟩
private def pos1267 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (814707/1048576), false⟩) (.split (.terminal ⟨(998549/262144), (175297/131072), (976177/1048576), false⟩) (.terminal ⟨(4994327/1048576), (1636691/1048576), (1117333/1048576), false⟩))) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1223745/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1423569/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (50127/32768), false⟩))
private def neg1267 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (324461/262144), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (342739/262144), true⟩)) (.terminal ⟨(1855467/524288), (331311/262144), (343959/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (45067/32768), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1541811/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (834877/524288), true⟩))
private theorem checked1267 : OrdinaryEvidence p1267 ⟨(5404237089472517/9007199254740992), 45⟩ :=
  .rays pos1267 neg1267 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1268 : TraceProfile := ⟨⟨11, 7, (20793/32768), (12787/65536), (23/256), (10259607107/10000000000), ⟨(205/64), (13/4)⟩⟩, 0, 10, 8⟩
private def pos1268 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (778243/1048576), false⟩) (.terminal ⟨(4048019/1048576), (1416411/1048576), (488599/524288), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1220947/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1422445/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (400879/262144), false⟩))
private def neg1268 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (1299789/1048576), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (1372357/1048576), true⟩)) (.terminal ⟨(948695/262144), (21073/16384), (689765/524288), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (360795/262144), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1542505/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (208773/131072), true⟩))
private theorem checked1268 : OrdinaryEvidence p1268 ⟨(5404237089472517/9007199254740992), 45⟩ :=
  .rays pos1268 neg1268 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1269 : TraceProfile := ⟨⟨11, 7, (20793/32768), (12685/65536), (5789/65536), (10369909421/10000000000), ⟨(207/64), (105/32)⟩⟩, 0, 10, 8⟩
private def pos1269 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (746635/1048576), false⟩) (.split (.terminal ⟨(2042085/524288), (712867/524288), (488967/524288), false⟩) (.terminal ⟨(4994327/1048576), (1636691/1048576), (1109161/1048576), false⟩))) (.terminal ⟨(6450703/1048576), (1905007/1048576), (304765/262144), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1421693/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (801575/524288), false⟩))
private def neg1269 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (1301075/1048576), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (1373287/1048576), true⟩)) (.terminal ⟨(481391/131072), (42629/32768), (345493/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1443867/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (771483/524288), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1670471/1048576), true⟩))
private theorem checked1269 : OrdinaryEvidence p1269 ⟨(5404237089472517/9007199254740992), 45⟩ :=
  .rays pos1269 neg1269 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1270 : TraceProfile := ⟨⟨11, 7, (20793/32768), (1567/8192), (1411/16384), (10533144517/10000000000), ⟨(105/32), (213/64)⟩⟩, 0, 10, 8⟩
private def pos1270 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (675255/1048576), false⟩) (.terminal ⟨(4138515/1048576), (1439595/1048576), (489529/524288), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (304049/262144), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (88785/65536), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1602599/1048576), false⟩))
private def neg1270 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (1302991/1048576), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (687337/524288), true⟩)) (.terminal ⟨(1968125/524288), (346763/262144), (346401/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1444895/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1543657/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (417725/262144), true⟩))
private theorem checked1270 : OrdinaryEvidence p1270 ⟨(5404237089472517/9007199254740992), 45⟩ :=
  .rays pos1270 neg1270 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1271 : TraceProfile := ⟨⟨11, 7, (20793/32768), (6219/32768), (5551/65536), (10640541317/10000000000), ⟨(53/16), (215/64)⟩⟩, 0, 10, 8⟩
private def pos1271 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (573711/1048576), false⟩) (.terminal ⟨(4174375/1048576), (1448641/1048576), (979723/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (151783/131072), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1419801/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (200279/131072), false⟩))
private def neg1271 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (1304259/1048576), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (687797/524288), true⟩)) (.terminal ⟨(1996635/524288), (1402133/1048576), (43375/32768), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (722789/524288), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1544117/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (835593/524288), true⟩))
private theorem checked1271 : OrdinaryEvidence p1271 ⟨(5404237089472517/9007199254740992), 45⟩ :=
  .rays pos1271 neg1271 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1272 : TraceProfile := ⟨⟨11, 7, (20793/32768), (12293/65536), (5415/65536), (10802224189/10000000000), ⟨(215/64), (109/32)⟩⟩, 0, 10, 8⟩
private def pos1272 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (641847/1048576), true⟩) (.terminal ⟨(4228507/1048576), (182769/131072), (980789/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1211331/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1418659/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1601679/1048576), false⟩))
private def neg1272 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (1306147/1048576), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (172121/131072), true⟩)) (.terminal ⟨(4078743/1048576), (356085/262144), (347887/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1446599/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (386201/262144), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (835807/524288), true⟩))
private theorem checked1272 : OrdinaryEvidence p1272 ⟨(5404237089472517/9007199254740992), 45⟩ :=
  .rays pos1272 neg1272 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1273 : TraceProfile := ⟨⟨11, 7, (20793/32768), (12199/65536), (5327/65536), (10908033923/10000000000), ⟨(217/64), (55/16)⟩⟩, 0, 10, 8⟩
private def pos1273 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3537951/1048576), (1275189/1048576), (353579/524288), true⟩) (.terminal ⟨(4265095/1048576), (735593/524288), (490801/524288), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (151169/131072), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1417895/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1601311/1048576), false⟩))
private def neg1273 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (326849/262144), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (1377879/1048576), true⟩)) (.terminal ⟨(1034127/262144), (719543/524288), (87119/65536), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1447277/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (772631/524288), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1671899/1048576), true⟩))
private theorem checked1273 : OrdinaryEvidence p1273 ⟨(5404237089472517/9007199254740992), 45⟩ :=
  .rays pos1273 neg1273 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1274 : TraceProfile := ⟨⟨11, 7, (20793/32768), (12059/65536), (5199/65536), (11063075039/10000000000), ⟨(55/16), (223/64)⟩⟩, 0, 10, 8⟩
private def pos1274 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(269973/65536), (1484493/1048576), (122841/131072), false⟩) (.terminal ⟨(6450703/1048576), (1905007/1048576), (603173/524288), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1416743/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (400189/262144), false⟩))
private def neg1274 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(678293/524288), (270049/1048576), (1309257/1048576), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (689619/524288), true⟩)) (.terminal ⟨(4222437/1048576), (1460645/1048576), (1397375/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (724145/524288), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (772973/524288), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (836163/524288), true⟩))
private theorem checked1274 : OrdinaryEvidence p1274 ⟨(5404237089472517/9007199254740992), 45⟩ :=
  .rays pos1274 neg1274 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1275 : TraceProfile := ⟨⟨11, 7, (20793/32768), (187/1024), (1279/16384), (11164974285/10000000000), ⟨(111/32), (225/64)⟩⟩, 0, 10, 8⟩
private def pos1275 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(4354737/1048576), (373249/262144), (983233/1048576), false⟩) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1204317/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1415973/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (800193/524288), false⟩))
private def neg1275 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(2083543/1048576), (719991/1048576), (334045/262144), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (1380141/1048576), true⟩)) (.terminal ⟨(2140839/524288), (1475255/1048576), (699855/524288), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (362241/262144), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (773201/524288), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (836305/524288), true⟩))
private theorem checked1275 : OrdinaryEvidence p1275 ⟨(5404237089472517/9007199254740992), 45⟩ :=
  .rays pos1275 neg1275 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1276 : TraceProfile := ⟨⟨11, 7, (20793/32768), (11833/65536), (1249/16384), (11316621436/10000000000), ⟨(225/64), (57/16)⟩⟩, 0, 10, 8⟩
private def pos1276 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(4409519/1048576), (188263/131072), (246103/262144), false⟩) (.terminal ⟨(6450703/1048576), (1905007/1048576), (600617/524288), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (353703/262144), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (799915/524288), false⟩))
private def neg1276 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(2083543/1048576), (719991/1048576), (668907/524288), true⟩) (.terminal ⟨(3538443/1048576), (1275335/1048576), (1381487/1048576), true⟩)) (.terminal ⟨(1091833/262144), (187003/131072), (1403089/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (724985/524288), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1547083/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (418259/262144), true⟩))
private theorem checked1276 : OrdinaryEvidence p1276 ⟨(5404237089472517/9007199254740992), 45⟩ :=
  .rays pos1276 neg1276 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def rowsPart17 : Nat → Option (OrdinaryRow ⟨(5404237089472517/9007199254740992), 45⟩)
  | 1266 => some ⟨p1266, checked1266⟩
  | 1267 => some ⟨p1267, checked1267⟩
  | 1268 => some ⟨p1268, checked1268⟩
  | 1269 => some ⟨p1269, checked1269⟩
  | 1270 => some ⟨p1270, checked1270⟩
  | 1271 => some ⟨p1271, checked1271⟩
  | 1272 => some ⟨p1272, checked1272⟩
  | 1273 => some ⟨p1273, checked1273⟩
  | 1274 => some ⟨p1274, checked1274⟩
  | 1275 => some ⟨p1275, checked1275⟩
  | 1276 => some ⟨p1276, checked1276⟩
  | _ => none

end Borcea.LowDegreeCover.Degree10Ordinary
