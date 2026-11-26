import Borcea.SmallFastOrdinary

namespace Borcea.LowDegreeCover.Degree14Ordinary

open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async true

private def p2020 : TraceProfile := ⟨⟨11, 7, (36319/65536), (15453/65536), (139/1024), (7688145075/10000000000), ⟨(161/64), (163/64)⟩⟩, 0, 14, 12⟩
private def pos2020 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3223977/1048576), (1177743/1048576), (957077/1048576), false⟩) (.terminal ⟨(1685699/524288), (1224627/1048576), (989919/1048576), false⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (78235/65536), false⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (717935/524288), false⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (402663/262144), false⟩))
private def neg2020 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1179635/1048576), (123493/1048576), (1261153/1048576), true⟩) (.terminal ⟨(2699733/1048576), (247915/262144), (661505/524288), true⟩)) (.terminal ⟨(1685699/524288), (1224627/1048576), (1345603/1048576), true⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (1423973/1048576), true⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (1530149/1048576), true⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (1662999/1048576), true⟩))
private theorem checked2020 : OrdinaryEvidence p2020 ⟨(14043/32768), 45⟩ :=
  .rays pos2020 neg2020 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p2023 : TraceProfile := ⟨⟨11, 7, (36319/65536), (15383/65536), (8807/65536), (7758536609/10000000000), ⟨(81/32), (41/16)⟩⟩, 0, 14, 12⟩
private def pos2023 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1909399/1048576), (314235/524288), (1004729/1048576), true⟩) (.terminal ⟨(3241499/1048576), (591713/524288), (478679/524288), false⟩)) (.terminal ⟨(1685699/524288), (1224627/1048576), (986579/1048576), false⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (625475/524288), false⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (1435515/1048576), false⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (805237/524288), false⟩))
private def neg2023 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1179635/1048576), (123493/1048576), (1261925/1048576), true⟩) (.terminal ⟨(2724381/1048576), (1001189/1048576), (662229/524288), true⟩)) (.terminal ⟨(1685699/524288), (1224627/1048576), (673063/524288), true⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (1424345/1048576), true⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (1530391/1048576), true⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (1663147/1048576), true⟩))
private theorem checked2023 : OrdinaryEvidence p2023 ⟨(14043/32768), 45⟩ :=
  .rays pos2023 neg2023 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p2026 : TraceProfile := ⟨⟨11, 7, (36319/65536), (15315/65536), (8719/65536), (7828387144/10000000000), ⟨(163/64), (165/64)⟩⟩, 0, 14, 12⟩
private def pos2026 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(814753/262144), (297269/262144), (239409/262144), false⟩) (.terminal ⟨(1685699/524288), (1224627/1048576), (491585/524288), false⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (156267/131072), false⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (1435159/1048576), false⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (1610295/1048576), false⟩))
private def neg2026 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1179635/1048576), (123493/1048576), (631347/524288), true⟩) (.terminal ⟨(2749181/1048576), (1010691/1048576), (662951/524288), true⟩)) (.terminal ⟨(1685699/524288), (1224627/1048576), (168331/131072), true⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (712359/524288), true⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (1530633/1048576), true⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (1663293/1048576), true⟩))
private theorem checked2026 : OrdinaryEvidence p2026 ⟨(14043/32768), 45⟩ :=
  .rays pos2026 neg2026 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p2035 : TraceProfile := ⟨⟨11, 7, (36319/65536), (7589/32768), (8547/65536), (7966970254/10000000000), ⟨(165/64), (167/64)⟩⟩, 0, 14, 12⟩
private def pos2035 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3293781/1048576), (300051/262144), (59883/65536), false⟩) (.terminal ⟨(1685699/524288), (1224627/1048576), (976131/1048576), false⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (312125/262144), false⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (717223/524288), false⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (804969/524288), false⟩))
private def neg2035 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1179635/1048576), (123493/1048576), (1264223/1048576), true⟩) (.terminal ⟨(2798683/1048576), (257351/262144), (1328759/1048576), true⟩)) (.terminal ⟨(1685699/524288), (1224627/1048576), (1347689/1048576), true⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (1425461/1048576), true⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (382779/262144), true⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (1663587/1048576), true⟩))
private theorem checked2035 : OrdinaryEvidence p2035 ⟨(14043/32768), 45⟩ :=
  .rays pos2035 neg2035 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p2038 : TraceProfile := ⟨⟨11, 7, (36319/65536), (15111/65536), (4231/32768), (8035579418/10000000000), ⟨(83/32), (21/8)⟩⟩, 0, 14, 12⟩
private def pos2038 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3311465/1048576), (602909/524288), (479223/524288), false⟩) (.terminal ⟨(1685699/524288), (1224627/1048576), (972495/1048576), false⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (1247677/1048576), false⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (179261/131072), false⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (1609759/1048576), false⟩))
private def neg2038 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1179635/1048576), (123493/1048576), (158123/131072), true⟩) (.terminal ⟨(88247/32768), (1038811/1048576), (665095/524288), true⟩)) (.terminal ⟨(1685699/524288), (1224627/1048576), (84263/65536), true⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (1425831/1048576), true⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (765679/524288), true⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (831867/524288), true⟩))
private theorem checked2038 : OrdinaryEvidence p2038 ⟨(14043/32768), 45⟩ :=
  .rays pos2038 neg2038 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p2043 : TraceProfile := ⟨⟨11, 7, (36319/65536), (15043/65536), (8379/65536), (8103825959/10000000000), ⟨(167/64), (169/64)⟩⟩, 0, 14, 12⟩
private def pos2043 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1909399/1048576), (314235/524288), (1019209/1048576), true⟩) (.terminal ⟨(3328891/1048576), (605661/524288), (958701/1048576), false⟩)) (.terminal ⟨(1685699/524288), (1224627/1048576), (484387/524288), false⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (623425/524288), false⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (1433731/1048576), false⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (1609581/1048576), false⟩))
private def neg2043 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1179635/1048576), (123493/1048576), (632871/524288), true⟩) (.terminal ⟨(712185/262144), (1047993/1048576), (665799/524288), true⟩)) (.terminal ⟨(1685699/524288), (1224627/1048576), (1348725/1048576), true⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (1426201/1048576), true⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (1531599/1048576), true⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (1663881/1048576), true⟩))
private theorem checked2043 : OrdinaryEvidence p2043 ⟨(14043/32768), 45⟩ :=
  .rays pos2043 neg2043 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p2046 : TraceProfile := ⟨⟨11, 7, (36319/65536), (14977/65536), (8297/65536), (8171525092/10000000000), ⟨(21/8), (85/32)⟩⟩, 0, 14, 12⟩
private def pos2046 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3346337/1048576), (1216803/1048576), (958961/1048576), false⟩) (.terminal ⟨(1685699/524288), (1224627/1048576), (482483/524288), false⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (1246021/1048576), false⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (358343/262144), false⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (804701/524288), false⟩))
private def neg2046 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1179635/1048576), (123493/1048576), (1266497/1048576), true⟩) (.terminal ⟨(1437051/524288), (1057287/1048576), (166627/131072), true⟩)) (.terminal ⟨(1685699/524288), (1224627/1048576), (674621/524288), true⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (1426571/1048576), true⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (23935/16384), true⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (1664027/1048576), true⟩))
private theorem checked2046 : OrdinaryEvidence p2046 ⟨(14043/32768), 45⟩ :=
  .rays pos2046 neg2046 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p2050 : TraceProfile := ⟨⟨11, 7, (36319/65536), (12787/65536), (23/256), (10468577622/10000000000), ⟨(205/64), (13/4)⟩⟩, 0, 14, 12⟩
private def pos2050 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(1684711/524288), (306003/262144), (653883/1048576), true⟩) (.terminal ⟨(4018065/1048576), (1408623/1048576), (970531/1048576), false⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (1211725/1048576), false⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (1419335/1048576), false⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (801255/524288), false⟩))
private def neg2050 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1179635/1048576), (123493/1048576), (646353/524288), true⟩) (.terminal ⟨(842479/262144), (612083/524288), (341879/262144), true⟩)) (.terminal ⟨(3868251/1048576), (342195/262144), (1381545/1048576), true⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (1439851/1048576), true⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (1540597/1048576), true⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (1669397/1048576), true⟩))
private theorem checked2050 : OrdinaryEvidence p2050 ⟨(14043/32768), 45⟩ :=
  .rays pos2050 neg2050 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

private def p2051 : TraceProfile := ⟨⟨11, 7, (36319/65536), (12685/65536), (5789/65536), (10577013360/10000000000), ⟨(207/64), (105/32)⟩⟩, 0, 14, 12⟩
private def pos2051 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(4054001/1048576), (177245/131072), (971249/1048576), false⟩) (.terminal ⟨(1573355/262144), (469781/262144), (1209749/1048576), false⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (354643/262144), false⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (1602143/1048576), false⟩))
private def neg2051 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1179635/1048576), (123493/1048576), (1294035/1048576), true⟩) (.terminal ⟨(842479/262144), (612083/524288), (1368465/1048576), true⟩)) (.terminal ⟨(490503/131072), (691895/524288), (1383951/1048576), true⟩)) (.terminal ⟨(1573355/262144), (469781/262144), (360137/262144), true⟩)) (.terminal ⟨(12137465/1048576), (641955/262144), (770531/524288), true⟩)) (.terminal ⟨(11912777/524288), (3275045/1048576), (417421/262144), true⟩))
private theorem checked2051 : OrdinaryEvidence p2051 ⟨(14043/32768), 45⟩ :=
  .rays pos2051 neg2051 rfl (by decide +kernel) (by decide) (by decide) (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))

def rowsPart13 : Nat → Option (OrdinaryRow ⟨(14043/32768), 45⟩)
  | 2020 => some ⟨p2020, checked2020⟩
  | 2023 => some ⟨p2023, checked2023⟩
  | 2026 => some ⟨p2026, checked2026⟩
  | 2035 => some ⟨p2035, checked2035⟩
  | 2038 => some ⟨p2038, checked2038⟩
  | 2043 => some ⟨p2043, checked2043⟩
  | 2046 => some ⟨p2046, checked2046⟩
  | 2050 => some ⟨p2050, checked2050⟩
  | 2051 => some ⟨p2051, checked2051⟩
  | _ => none

end Borcea.LowDegreeCover.Degree14Ordinary
