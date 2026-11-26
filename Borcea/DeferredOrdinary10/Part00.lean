import Borcea.DeferredOrdinary10.Core

namespace Borcea.LowDegreeCover.DeferredOrdinary10
open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false


private def p1 : TraceProfile := ⟨⟨11, 7, (19373/65536), (3691/16384), (8319/16384), (-3710163364/10000000000), ⟨(37/64), (5/8)⟩⟩, 0, 10, 8⟩
private def pos1 : OrdinaryRays.Certificate := (.split (.terminal ⟨(357243/262144), (162279/524288), (250999/262144), false⟩) (.terminal ⟨(5978851/262144), (204937/65536), (408157/262144), false⟩))
private def neg1 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(810937/1048576), (-269481/1048576), (1094681/1048576), true⟩) (.terminal ⟨(28437/32768), (-148647/1048576), (1105297/1048576), true⟩)) (.terminal ⟨(124123/131072), (-57119/1048576), (1113745/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1146843/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (1199685/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1276121/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1376853/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1500407/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1644993/1048576), true⟩))
private theorem checked1 : OrdinaryEvidence p1 domain :=
  .rays pos1 neg1 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row1 : Option (OrdinaryRow domain) :=
  some ⟨p1,checked1⟩


private def p2 : TraceProfile := ⟨⟨11, 7, (10989/65536), (4865/16384), (16985/32768), (-3727469446/10000000000), ⟨(35/64), (19/32)⟩⟩, 0, 10, 8⟩
private def pos2 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(644129/524288), (107929/524288), (982671/1048576), false⟩) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1339733/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (739533/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (408239/262144), false⟩))
private def neg2 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (1110431/1048576), true⟩) (.terminal ⟨(1136149/1048576), (21027/262144), (1124417/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1144089/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (1197587/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1274675/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (687969/524288), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1499861/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1644679/1048576), true⟩))
private theorem checked2 : OrdinaryEvidence p2 domain :=
  .rays pos2 neg2 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row2 : Option (OrdinaryRow domain) :=
  some ⟨p2,checked2⟩


private def p3 : TraceProfile := ⟨⟨11, 7, (11591/65536), (9987/32768), (8319/16384), (-3512760105/10000000000), ⟨(37/64), (5/8)⟩⟩, 0, 10, 8⟩
private def pos3 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(654827/524288), (116565/524288), (980255/1048576), false⟩) (.terminal ⟨(3539919/1048576), (318943/262144), (1211665/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (669327/524288), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1478471/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (408157/262144), false⟩))
private def neg3 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (139215/131072), true⟩) (.terminal ⟨(1147935/1048576), (47465/524288), (1128557/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1146843/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (1199685/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1276121/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1376853/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1500407/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1644993/1048576), true⟩))
private theorem checked3 : OrdinaryEvidence p3 domain :=
  .rays pos3 neg3 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row3 : Option (OrdinaryRow domain) :=
  some ⟨p3,checked3⟩


private def p5 : TraceProfile := ⟨⟨11, 7, (14341/65536), (12421/65536), (36621/65536), (-4689469341/10000000000), ⟨(27/64), (15/32)⟩⟩, 0, 10, 8⟩
private def pos5 : OrdinaryRays.Certificate := (.terminal ⟨(1304771/1048576), (229213/1048576), (252797/262144), false⟩)
private def neg5 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(810937/1048576), (-269481/1048576), (268909/262144), true⟩) (.terminal ⟨(944269/1048576), (-54933/524288), (1091283/1048576), true⟩)) (.terminal ⟨(124123/131072), (-57119/1048576), (1096679/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1132653/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (594483/524288), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (158599/131072), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1372241/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1497665/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (821709/524288), true⟩))
private theorem checked5 : OrdinaryEvidence p5 domain :=
  .rays pos5 neg5 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row5 : Option (OrdinaryRow domain) :=
  some ⟨p5,checked5⟩


private def p8 : TraceProfile := ⟨⟨11, 7, (9483/65536), (4479/16384), (17829/32768), (-4246990018/10000000000), ⟨(15/32), (33/64)⟩⟩, 0, 10, 8⟩
private def pos8 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1238235/1048576), (87165/524288), (989263/1048576), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (277039/262144), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1218433/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1342407/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (370137/262144), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1633775/1048576), false⟩))
private def neg8 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (1101941/1048576), true⟩) (.terminal ⟨(554911/524288), (59525/1048576), (1113959/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1137023/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (1192243/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1271017/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (686817/524288), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1498491/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (410973/262144), true⟩))
private theorem checked8 : OrdinaryEvidence p8 domain :=
  .rays pos8 neg8 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row8 : Option (OrdinaryRow domain) :=
  some ⟨p8,checked8⟩


private def p9 : TraceProfile := ⟨⟨11, 7, (10085/65536), (18579/65536), (34993/65536), (-4042822316/10000000000), ⟨(1/2), (35/64)⟩⟩, 0, 10, 8⟩
private def pos9 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(157199/131072), (47649/262144), (246631/262144), false⟩) (.terminal ⟨(3539919/1048576), (318943/262144), (608261/524288), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1341341/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (369989/262144), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (204181/131072), false⟩))
private def neg9 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (138173/131072), true⟩) (.terminal ⟨(279955/262144), (68929/1048576), (1118161/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1139881/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (597199/524288), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (159061/131072), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1374559/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (46845/32768), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1644207/1048576), true⟩))
private theorem checked9 : OrdinaryEvidence p9 domain :=
  .rays pos9 neg9 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row9 : Option (OrdinaryRow domain) :=
  some ⟨p9,checked9⟩


private def p10 : TraceProfile := ⟨⟨11, 7, (6075/16384), (16583/65536), (3373/8192), (-1689180375/10000000000), ⟨(55/64), (29/32)⟩⟩, 0, 10, 8⟩
private def pos10 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(104311/65536), (487355/1048576), (248373/262144), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (132551/131072), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (298285/262144), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1328703/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (736525/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (814827/524288), false⟩))
private def neg10 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(969943/1048576), (-81737/1048576), (17797/16384), true⟩) (.terminal ⟨(42401/32768), (270239/1048576), (1170005/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (608821/524288), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1288709/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (692465/524288), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (376317/262144), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1647805/1048576), true⟩))
private theorem checked10 : OrdinaryEvidence p10 domain :=
  .rays pos10 neg10 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row10 : Option (OrdinaryRow domain) :=
  some ⟨p10,checked10⟩


private def p12 : TraceProfile := ⟨⟨11, 7, (8505/32768), (22435/65536), (3373/8192), (-1514023774/10000000000), ⟨(55/64), (29/32)⟩⟩, 0, 10, 8⟩
private def pos12 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(383413/262144), (398689/1048576), (964321/1048576), false⟩) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1328703/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (736525/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (814827/524288), false⟩))
private def neg12 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (285245/262144), true⟩) (.terminal ⟨(1286463/1048576), (53599/262144), (1164725/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1170005/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (608821/524288), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1288709/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (692465/524288), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (376317/262144), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1647805/1048576), true⟩))
private theorem checked12 : OrdinaryEvidence p12 domain :=
  .rays pos12 neg12 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row12 : Option (OrdinaryRow domain) :=
  some ⟨p12,checked12⟩


private def p13 : TraceProfile := ⟨⟨11, 7, (4403/16384), (22519/65536), (26315/65536), (-1293356083/10000000000), ⟨(57/64), (15/16)⟩⟩, 0, 10, 8⟩
private def pos13 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(390375/262144), (208779/524288), (963155/1048576), false⟩) (.terminal ⟨(6136135/524288), (1289701/524288), (184055/131072), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (814661/524288), false⟩))
private def neg13 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (285945/262144), true⟩) (.terminal ⟨(1305515/1048576), (229811/1048576), (1168627/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (18319/16384), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (609771/524288), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1290063/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (692905/524288), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (752901/524288), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1648115/1048576), true⟩))
private theorem checked13 : OrdinaryEvidence p13 domain :=
  .rays pos13 neg13 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row13 : Option (OrdinaryRow domain) :=
  some ⟨p13,checked13⟩


private def p15 : TraceProfile := ⟨⟨11, 7, (23009/65536), (16447/65536), (14003/32768), (-2002983864/10000000000), ⟨(13/16), (55/64)⟩⟩, 0, 10, 8⟩
private def pos15 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(1622087/1048576), (228737/524288), (496969/524288), false⟩) (.terminal ⟨(3539919/1048576), (318943/262144), (1196349/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1330393/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (736981/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (203769/131072), false⟩))
private def neg15 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(971639/1048576), (-79905/1048576), (283709/262144), true⟩) (.terminal ⟨(42401/32768), (270239/1048576), (291583/262144), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (607379/524288), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (643331/524288), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1383603/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (94029/65536), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (823669/524288), true⟩))
private theorem checked15 : OrdinaryEvidence p15 domain :=
  .rays pos15 neg15 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row15 : Option (OrdinaryRow domain) :=
  some ⟨p15,checked15⟩


private def p16 : TraceProfile := ⟨⟨11, 7, (969/4096), (11043/32768), (28697/65536), (-2070230735/10000000000), ⟨(25/32), (53/64)⟩⟩, 0, 10, 8⟩
private def pos16 : OrdinaryRays.Certificate := (.terminal ⟨(1466343/1048576), (87907/262144), (967735/1048576), false⟩)
private def neg16 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (1133795/1048576), true⟩) (.terminal ⟨(1242321/1048576), (177785/1048576), (1154891/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1163845/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (303203/262144), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (642643/524288), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1382715/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1503927/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1647027/1048576), true⟩))
private theorem checked16 : OrdinaryEvidence p16 domain :=
  .rays pos16 neg16 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row16 : Option (OrdinaryRow domain) :=
  some ⟨p16,checked16⟩


private def p17 : TraceProfile := ⟨⟨11, 7, (8053/32768), (5563/16384), (14003/32768), (-1847240291/10000000000), ⟨(13/16), (55/64)⟩⟩, 0, 10, 8⟩
private def pos17 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(373155/262144), (370253/1048576), (966227/1048576), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (533427/524288), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1196349/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1330393/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (736981/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (203769/131072), false⟩))
private def neg17 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (568351/524288), true⟩) (.terminal ⟨(629701/524288), (24013/131072), (144855/131072), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (291583/262144), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (607379/524288), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (643331/524288), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1383603/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (94029/65536), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (823669/524288), true⟩))
private theorem checked17 : OrdinaryEvidence p17 domain :=
  .rays pos17 neg17 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row17 : Option (OrdinaryRow domain) :=
  some ⟨p17,checked17⟩


private def p18 : TraceProfile := ⟨⟨11, 7, (3575/8192), (16699/65536), (23753/65536), (-659795048/10000000000), ⟨(65/64), (17/16)⟩⟩, 0, 10, 8⟩
private def pos18 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(1834265/1048576), (73297/131072), (993777/1048576), false⟩) (.terminal ⟨(6450703/1048576), (1905007/1048576), (41343/32768), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (734993/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (406997/262144), false⟩))
private def neg18 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(405499/524288), (-269403/1048576), (1139433/1048576), true⟩) (.terminal ⟨(124123/131072), (-57119/1048576), (1154605/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (295443/262144), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (1226971/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (323849/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1389297/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (188491/131072), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1649355/1048576), true⟩))
private theorem checked18 : OrdinaryEvidence p18 domain :=
  .rays pos18 neg18 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row18 : Option (OrdinaryRow domain) :=
  some ⟨p18,checked18⟩


private def p19 : TraceProfile := ⟨⟨11, 7, (7365/16384), (16673/65536), (23145/65536), (-458458117/10000000000), ⟨(67/64), (35/32)⟩⟩, 0, 10, 8⟩
private def pos19 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1868583/1048576), (151453/262144), (994083/1048576), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (128995/131072), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (589879/524288), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (330453/262144), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (183671/131072), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (813827/524288), false⟩))
private def neg19 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(405499/524288), (-269403/1048576), (71391/65536), true⟩) (.terminal ⟨(124123/131072), (-57119/1048576), (1157213/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1184043/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (614393/524288), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1296709/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1390161/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1508457/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1649663/1048576), true⟩))
private theorem checked19 : OrdinaryEvidence p19 domain :=
  .rays pos19 neg19 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row19 : Option (OrdinaryRow domain) :=
  some ⟨p19,checked19⟩


private def p20 : TraceProfile := ⟨⟨11, 7, (32901/65536), (16449/65536), (20851/65536), (327904259/10000000000), ⟨(75/64), (39/32)⟩⟩, 0, 10, 8⟩
private def pos20 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(2010301/1048576), (170617/262144), (249041/262144), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (504999/524288), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (585151/524288), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (164637/131072), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1466883/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (203289/131072), false⟩))
private def neg20 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(405499/524288), (-269403/1048576), (1153145/1048576), true⟩) (.terminal ⟨(124123/131072), (-57119/1048576), (1167309/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (298219/262144), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (308973/262144), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (650941/524288), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (87099/65536), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1510561/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (103181/65536), true⟩))
private theorem checked20 : OrdinaryEvidence p20 domain :=
  .rays pos20 neg20 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row20 : Option (OrdinaryRow domain) :=
  some ⟨p20,checked20⟩


private def p21 : TraceProfile := ⟨⟨11, 7, (33761/65536), (16369/65536), (20313/65536), (519364821/10000000000), ⟨(77/64), (5/4)⟩⟩, 0, 10, 8⟩
private def pos21 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(127907/65536), (701187/1048576), (31151/32768), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (1961/2048), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1167865/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (328975/262144), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1466257/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1625975/1048576), false⟩))
private def neg21 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(405499/524288), (-269403/1048576), (1155773/1048576), true⟩) (.terminal ⟨(124123/131072), (-57119/1048576), (1169753/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (74689/65536), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (1237631/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (325789/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (5447/4096), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (377771/262144), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1651203/1048576), true⟩))
private theorem checked21 : OrdinaryEvidence p21 domain :=
  .rays pos21 neg21 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row21 : Option (OrdinaryRow domain) :=
  some ⟨p21,checked21⟩


private def p22 : TraceProfile := ⟨⟨11, 7, (30751/65536), (8305/32768), (11129/32768), (-159926412/10000000000), ⟨(35/32), (73/64)⟩⟩, 0, 10, 8⟩
private def pos22 : OrdinaryRays.Certificate := (.split (.terminal ⟨(480257/262144), (634837/1048576), (497365/524288), false⟩) (.terminal ⟨(5978851/262144), (204937/65536), (1627151/1048576), false⟩))
private def neg22 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(405499/524288), (-269403/1048576), (286603/262144), true⟩) (.terminal ⟨(124123/131072), (-57119/1048576), (1161061/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (593701/524288), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (153935/131072), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1298663/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1391451/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (11791/8192), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (825063/524288), true⟩))
private theorem checked22 : OrdinaryEvidence p22 domain :=
  .rays pos22 neg22 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row22 : Option (OrdinaryRow domain) :=
  some ⟨p22,checked22⟩


private def p23 : TraceProfile := ⟨⟨11, 7, (31611/65536), (16553/65536), (21685/65536), (36717579/10000000000), ⟨(9/8), (75/64)⟩⟩, 0, 10, 8⟩
private def pos23 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(122281/65536), (163505/262144), (497629/524288), false⟩) (.terminal ⟨(6450703/1048576), (1905007/1048576), (329719/262144), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (733909/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (25419/16384), false⟩))
private def neg23 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(405499/524288), (-269403/1048576), (574567/524288), true⟩) (.terminal ⟨(124123/131072), (-57119/1048576), (1163585/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1189609/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (154157/131072), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (324989/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1392307/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (754887/524288), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (825217/524288), true⟩))
private theorem checked23 : OrdinaryEvidence p23 domain :=
  .rays pos23 neg23 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row23 : Option (OrdinaryRow domain) :=
  some ⟨p23,checked23⟩


private def p25 : TraceProfile := ⟨⟨11, 7, (13655/32768), (16711/65536), (12345/32768), (-964937919/10000000000), ⟨(31/32), (65/64)⟩⟩, 0, 10, 8⟩
private def pos25 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(891723/524288), (278457/524288), (993449/1048576), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (522191/524288), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (296361/262144), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (662355/524288), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1470909/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1628489/1048576), false⟩))
private def neg25 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(405499/524288), (-269403/1048576), (70945/65536), true⟩) (.terminal ⟨(124123/131072), (-57119/1048576), (35957/32768), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (294579/262144), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (1224217/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (323353/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (346999/262144), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1507133/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1648891/1048576), true⟩))
private theorem checked25 : OrdinaryEvidence p25 domain :=
  .rays pos25 neg25 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row25 : Option (OrdinaryRow domain) :=
  some ⟨p25,checked25⟩


private def p26 : TraceProfile := ⟨⟨11, 7, (18515/65536), (353/1024), (25331/65536), (-965387822/10000000000), ⟨(15/16), (63/64)⟩⟩, 0, 10, 8⟩
private def pos26 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(401053/262144), (445855/1048576), (60101/65536), false⟩) (.terminal ⟨(3539919/1048576), (318943/262144), (593837/524288), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (662929/524288), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1471523/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1628823/1048576), false⟩))
private def neg26 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (1147903/1048576), true⟩) (.terminal ⟨(667643/524288), (126727/524288), (146803/131072), true⟩)) (.split (.terminal ⟨(1356709/1048576), (4221/16384), (36749/32768), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (1200495/1048576), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (152795/131072), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (646039/524288), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (346781/262144), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (753301/524288), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1648581/1048576), true⟩))
private theorem checked26 : OrdinaryEvidence p26 domain :=
  .rays pos26 neg26 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row26 : Option (OrdinaryRow domain) :=
  some ⟨p26,checked26⟩


private def p31 : TraceProfile := ⟨⟨11, 7, (1637/8192), (21023/65536), (15757/32768), (-2963461247/10000000000), ⟨(21/32), (45/64)⟩⟩, 0, 10, 8⟩
private def pos31 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(341571/262144), (138759/524288), (487375/524288), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (67925/65536), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1206689/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (667967/524288), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1476977/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1631805/1048576), false⟩))
private def neg31 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (560849/524288), true⟩) (.terminal ⟨(590339/524288), (31105/262144), (284703/262144), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1153561/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (301209/262144), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (319923/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (689563/524288), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1501767/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1645777/1048576), true⟩))
private theorem checked31 : OrdinaryEvidence p31 domain :=
  .rays pos31 neg31 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row31 : Option (OrdinaryRow domain) :=
  some ⟨p31,checked31⟩


private def p32 : TraceProfile := ⟨⟨11, 7, (6247/32768), (20643/65536), (32221/65536), (-3184893529/10000000000), ⟨(5/8), (43/64)⟩⟩, 0, 10, 8⟩
private def pos32 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1343021/1048576), (259511/1048576), (976841/1048576), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (1090537/1048576), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (604347/524288), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (668513/524288), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (184697/131072), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (816067/524288), false⟩))
private def neg32 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (279637/262144), true⟩) (.terminal ⟨(145881/131072), (112245/1048576), (1134729/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (575451/524288), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (1202791/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1278271/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1378219/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (187653/131072), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (205683/131072), true⟩))
private theorem checked32 : OrdinaryEvidence p32 domain :=
  .rays pos32 neg32 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row32 : Option (OrdinaryRow domain) :=
  some ⟨p32,checked32⟩


private def p33 : TraceProfile := ⟨⟨11, 7, (13999/65536), (21503/65536), (7613/16384), (-2629389822/10000000000), ⟨(45/64), (3/4)⟩⟩, 0, 10, 8⟩
private def pos33 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(87665/65536), (9533/32768), (242973/262144), false⟩) (.terminal ⟨(6450703/1048576), (1905007/1048576), (667143/524288), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1476077/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (815655/524288), false⟩))
private def neg33 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (563163/524288), true⟩) (.terminal ⟨(1202387/1048576), (143525/1048576), (1144883/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (578741/524288), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (150983/131072), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1281807/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (690239/524288), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1502579/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (823123/524288), true⟩))
private theorem checked33 : OrdinaryEvidence p33 domain :=
  .rays pos33 neg33 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row33 : Option (OrdinaryRow domain) :=
  some ⟨p33,checked33⟩


private def p34 : TraceProfile := ⟨⟨11, 7, (14601/65536), (2721/8192), (29747/65536), (-2405936533/10000000000), ⟨(47/64), (25/32)⟩⟩, 0, 10, 8⟩
private def pos34 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(713773/524288), (323511/1048576), (970111/1048576), false⟩) (.terminal ⟨(3539919/1048576), (318943/262144), (600793/524288), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1333181/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (737737/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (407745/262144), false⟩))
private def neg34 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (564675/524288), true⟩) (.terminal ⟨(1217867/1048576), (156939/1048576), (287227/262144), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (290013/262144), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (604929/524288), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1283205/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1381375/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1503119/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1646559/1048576), true⟩))
private theorem checked34 : OrdinaryEvidence p34 domain :=
  .rays pos34 neg34 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row34 : Option (OrdinaryRow domain) :=
  some ⟨p34,checked34⟩


private def p35 : TraceProfile := ⟨⟨11, 7, (5005/16384), (22593/65536), (23753/65536), (-427133166/10000000000), ⟨(65/64), (17/16)⟩⟩, 0, 10, 8⟩
private def pos35 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(209711/131072), (246407/524288), (959575/1048576), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (259259/262144), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (295513/262144), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (41343/32768), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (734993/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (406997/262144), false⟩))
private def neg35 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (1154585/1048576), true⟩) (.terminal ⟨(1356463/1048576), (134977/524288), (590873/524288), true⟩)) (.split (.terminal ⟨(1388469/1048576), (36801/131072), (1183965/1048576), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (1205625/1048576), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (1226971/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (323849/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1389297/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (188491/131072), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1649355/1048576), true⟩))
private theorem checked35 : OrdinaryEvidence p35 domain :=
  .rays pos35 neg35 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row35 : Option (OrdinaryRow domain) :=
  some ⟨p35,checked35⟩


private def p36 : TraceProfile := ⟨⟨11, 7, (10311/32768), (11279/32768), (23145/65536), (-205188018/10000000000), ⟨(67/64), (35/32)⟩⟩, 0, 10, 8⟩
private def pos36 : OrdinaryRays.Certificate := (.terminal ⟨(854027/524288), (511623/1048576), (479495/524288), false⟩)
private def neg36 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (578597/524288), true⟩) (.terminal ⟨(1356463/1048576), (134977/524288), (592009/524288), true⟩)) (.split (.terminal ⟨(1410943/1048576), (77811/262144), (1187737/1048576), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (1207641/1048576), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (614393/524288), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1296709/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1390161/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1508457/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1649663/1048576), true⟩))
private theorem checked36 : OrdinaryEvidence p36 domain :=
  .rays pos36 neg36 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row36 : Option (OrdinaryRow domain) :=
  some ⟨p36,checked36⟩


private def p37 : TraceProfile := ⟨⟨11, 7, (10763/32768), (2809/8192), (11129/32768), (147668958/10000000000), ⟨(35/32), (73/64)⟩⟩, 0, 10, 8⟩
private def pos37 : OrdinaryRays.Certificate := (.terminal ⟨(1758261/1048576), (542001/1048576), (959247/1048576), false⟩)
private def neg37 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (580521/524288), true⟩) (.terminal ⟨(1356463/1048576), (134977/524288), (1187377/1048576), true⟩)) (.split (.terminal ⟨(1446039/1048576), (21063/65536), (1193355/1048576), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (302657/262144), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (153935/131072), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1298663/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1391451/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (11791/8192), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (825063/524288), true⟩))
private theorem checked37 : OrdinaryEvidence p37 domain :=
  .rays pos37 neg37 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row37 : Option (OrdinaryRow domain) :=
  some ⟨p37,checked37⟩


private def p38 : TraceProfile := ⟨⟨11, 7, (16343/32768), (4117/16384), (5247/16384), (227831972/10000000000), ⟨(75/64), (77/64)⟩⟩, 0, 10, 8⟩
private def pos38 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(339085/262144), (269859/1048576), (743821/1048576), false⟩) (.terminal ⟨(998719/524288), (675737/1048576), (996847/1048576), false⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (126613/131072), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1171509/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1317691/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1467195/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (101655/65536), false⟩))
private def neg38 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(405499/524288), (-269403/1048576), (1153145/1048576), true⟩) (.terminal ⟨(124123/131072), (-57119/1048576), (1167309/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (298219/262144), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (308973/262144), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (650941/524288), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (87099/65536), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1510561/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (103181/65536), true⟩))
private theorem checked38 : OrdinaryEvidence p38 domain :=
  .rays pos38 neg38 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row38 : Option (OrdinaryRow domain) :=
  some ⟨p38,checked38⟩


private def p40 : TraceProfile := ⟨⟨11, 7, (8279/16384), (8215/32768), (20715/65536), (324681942/10000000000), ⟨(19/16), (39/32)⟩⟩, 0, 10, 8⟩
private def pos40 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(503901/262144), (342615/524288), (124649/131072), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (504999/524288), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (585151/524288), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (164637/131072), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1466883/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (203289/131072), false⟩))
private def neg40 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(405499/524288), (-269403/1048576), (1154463/1048576), true⟩) (.terminal ⟨(124123/131072), (-57119/1048576), (1168535/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1193953/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (1236763/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (162815/131072), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1394009/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1510823/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1651049/1048576), true⟩))
private theorem checked40 : OrdinaryEvidence p40 domain :=
  .rays pos40 neg40 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row40 : Option (OrdinaryRow domain) :=
  some ⟨p40,checked40⟩


private def p42 : TraceProfile := ⟨⟨11, 7, (16773/32768), (8195/32768), (10223/32768), (420943377/10000000000), ⟨(77/64), (79/64)⟩⟩, 0, 10, 8⟩
private def pos42 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(2033677/1048576), (347295/524288), (498759/524288), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (503521/524288), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1169087/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1316499/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (733285/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (50817/32768), false⟩))
private def neg42 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(405499/524288), (-269403/1048576), (1155773/1048576), true⟩) (.terminal ⟨(124123/131072), (-57119/1048576), (1169753/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (74689/65536), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (1237631/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (325789/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (5447/4096), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (377771/262144), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1651203/1048576), true⟩))
private theorem checked42 : OrdinaryEvidence p42 domain :=
  .rays pos42 neg42 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row42 : Option (OrdinaryRow domain) :=
  some ⟨p42,checked42⟩


private def p44 : TraceProfile := ⟨⟨11, 7, (4247/8192), (4087/16384), (20181/65536), (516621836/10000000000), ⟨(39/32), (5/4)⟩⟩, 0, 10, 8⟩
private def pos44 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(2052119/1048576), (88007/131072), (498957/524288), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (1961/2048), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1167865/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (328975/262144), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1466257/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1625975/1048576), false⟩))
private def neg44 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(405499/524288), (-269403/1048576), (578537/524288), true⟩) (.terminal ⟨(124123/131072), (-57119/1048576), (292741/262144), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1196089/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (1238495/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1303791/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1394855/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1511345/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (412839/262144), true⟩))
private theorem checked44 : OrdinaryEvidence p44 domain :=
  .rays pos44 neg44 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row44 : Option (OrdinaryRow domain) :=
  some ⟨p44,checked44⟩


private def p46 : TraceProfile := ⟨⟨11, 7, (19117/65536), (22609/65536), (12345/32768), (-748546728/10000000000), ⟨(31/32), (65/64)⟩⟩, 0, 10, 8⟩
private def pos46 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(816637/524288), (464681/1048576), (960723/1048576), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (522191/524288), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (296361/262144), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (662355/524288), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1470909/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1628489/1048576), false⟩))
private def neg46 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (287651/262144), true⟩) (.terminal ⟨(1174723/1048576), (59559/524288), (1164949/1048576), true⟩)) (.split (.terminal ⟨(1356709/1048576), (4221/16384), (1178307/1048576), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (1202563/1048576), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (1224217/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (323353/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (346999/262144), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1507133/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1648891/1048576), true⟩))
private theorem checked46 : OrdinaryEvidence p46 domain :=
  .rays pos46 neg46 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row46 : Option (OrdinaryRow domain) :=
  some ⟨p46,checked46⟩


private def p47 : TraceProfile := ⟨⟨11, 7, (9935/32768), (22599/65536), (23907/65536), (-539000410/10000000000), ⟨(65/64), (67/64)⟩⟩, 0, 10, 8⟩
private def pos47 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(416685/262144), (485949/1048576), (240223/262144), false⟩) (.terminal ⟨(3539919/1048576), (318943/262144), (1183189/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1323555/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (735147/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1628155/1048576), false⟩))
private def neg47 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (1154585/1048576), true⟩) (.terminal ⟨(1174723/1048576), (59559/524288), (146081/131072), true⟩)) (.split (.terminal ⟨(1379437/1048576), (71891/262144), (591671/524288), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (1205625/1048576), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (1226971/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (323849/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1389297/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (188491/131072), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1649355/1048576), true⟩))
private theorem checked47 : OrdinaryEvidence p47 domain :=
  .rays pos47 neg47 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row47 : Option (OrdinaryRow domain) :=
  some ⟨p47,checked47⟩


private def p49 : TraceProfile := ⟨⟨11, 7, (20171/65536), (11293/32768), (1475/4096), (-432173303/10000000000), ⟨(33/32), (17/16)⟩⟩, 0, 10, 8⟩
private def pos49 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1681633/1048576), (495277/1048576), (240133/262144), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (259259/262144), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (295513/262144), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (41343/32768), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (734993/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (406997/262144), false⟩))
private def neg49 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (577947/524288), true⟩) (.terminal ⟨(1174723/1048576), (59559/524288), (1169865/1048576), true⟩)) (.split (.terminal ⟨(695237/524288), (295921/1048576), (1185229/1048576), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (301659/262144), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (1227881/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1296053/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (694865/524288), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1508193/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1649509/1048576), true⟩))
private theorem checked49 : OrdinaryEvidence p49 domain :=
  .rays pos49 neg49 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row49 : Option (OrdinaryRow domain) :=
  some ⟨p49,checked49⟩


private def p51 : TraceProfile := ⟨⟨11, 7, (2559/8192), (2821/8192), (91/256), (-325868744/10000000000), ⟨(67/64), (69/64)⟩⟩, 0, 10, 8⟩
private def pos51 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1696961/1048576), (504791/1048576), (240069/262144), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (1034517/1048576), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (295227/262144), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1322395/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1469677/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1627821/1048576), false⟩))
private def neg51 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (578597/524288), true⟩) (.terminal ⟨(1174723/1048576), (59559/524288), (1171075/1048576), true⟩)) (.split (.terminal ⟨(175209/131072), (76083/262144), (1187109/1048576), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (1207641/1048576), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (614393/524288), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1296709/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1390161/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1508457/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1649663/1048576), true⟩))
private theorem checked51 : OrdinaryEvidence p51 domain :=
  .rays pos51 neg51 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row51 : Option (OrdinaryRow domain) :=
  some ⟨p51,checked51⟩


private def p53 : TraceProfile := ⟨⟨11, 7, (20773/65536), (11273/32768), (22995/65536), (-220155898/10000000000), ⟨(17/16), (35/32)⟩⟩, 0, 10, 8⟩
private def pos53 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(1712197/1048576), (128541/262144), (479999/524288), false⟩) (.terminal ⟨(6450703/1048576), (1905007/1048576), (330453/262144), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (183671/131072), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (813827/524288), false⟩))
private def neg53 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (1158485/1048576), true⟩) (.split (.terminal ⟨(587331/524288), (14883/131072), (1172273/1048576), true⟩) (.terminal ⟨(339131/262144), (270001/1048576), (296287/262144), true⟩))) (.split (.terminal ⟨(706581/524288), (78223/262144), (9289/8192), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (604321/524288), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (153711/131072), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (648681/524288), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (679/512), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1508721/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (824909/524288), true⟩))
private theorem checked53 : OrdinaryEvidence p53 domain :=
  .rays pos53 neg53 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row53 : Option (OrdinaryRow domain) :=
  some ⟨p53,checked53⟩


private def p55 : TraceProfile := ⟨⟨11, 7, (18967/65536), (22607/65536), (24849/65536), (-862490631/10000000000), ⟨(31/32), 1⟩⟩, 0, 10, 8⟩
private def pos55 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(1622451/1048576), (457709/1048576), (962061/1048576), false⟩) (.terminal ⟨(6136135/524288), (1289701/524288), (91951/65536), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (101791/65536), false⟩))
private def neg55 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (287651/262144), true⟩) (.terminal ⟨(1174723/1048576), (59559/524288), (1164949/1048576), true⟩)) (.split (.terminal ⟨(1356709/1048576), (4221/16384), (1178307/1048576), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (1202563/1048576), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (1224217/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (323353/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (346999/262144), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1507133/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1648891/1048576), true⟩))
private theorem checked55 : OrdinaryEvidence p55 domain :=
  .rays pos55 neg55 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row55 : Option (OrdinaryRow domain) :=
  some ⟨p55,checked55⟩


private def p57 : TraceProfile := ⟨⟨11, 7, (4817/16384), (11305/32768), (6133/16384), (-754302823/10000000000), ⟨(63/64), (65/64)⟩⟩, 0, 10, 8⟩
private def pos57 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(818533/524288), (58389/131072), (240409/262144), false⟩) (.terminal ⟨(3539919/1048576), (318943/262144), (296361/262144), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (662355/524288), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1470909/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1628489/1048576), false⟩))
private def neg57 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (287985/262144), true⟩) (.terminal ⟨(1174723/1048576), (59559/524288), (583095/524288), true⟩)) (.split (.terminal ⟨(678935/524288), (271041/1048576), (294887/262144), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (1203589/1048576), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (1225139/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1294075/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1388431/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1507399/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1649045/1048576), true⟩))
private theorem checked57 : OrdinaryEvidence p57 domain :=
  .rays pos57 neg57 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row57 : Option (OrdinaryRow domain) :=
  some ⟨p57,checked57⟩


private def p67 : TraceProfile := ⟨⟨11, 7, (21977/65536), (1401/4096), (21827/65536), (227348781/10000000000), ⟨(9/8), (37/32)⟩⟩, 0, 10, 8⟩
private def pos67 : OrdinaryRays.Certificate := (.terminal ⟨(1775735/1048576), (552371/1048576), (119939/131072), false⟩)
private def neg67 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (581783/524288), true⟩) (.terminal ⟨(1356463/1048576), (134977/524288), (1189585/1048576), true⟩)) (.split (.terminal ⟨(1460603/1048576), (86879/262144), (1196443/1048576), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (1212595/1048576), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (154157/131072), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (324989/262144), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1392307/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (754887/524288), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (825217/524288), true⟩))
private theorem checked67 : OrdinaryEvidence p67 domain :=
  .rays pos67 neg67 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row67 : Option (OrdinaryRow domain) :=
  some ⟨p67,checked67⟩


private def p69 : TraceProfile := ⟨⟨11, 7, (11139/32768), (11187/32768), (21543/65536), (345434747/10000000000), ⟨(73/64), (75/64)⟩⟩, 0, 10, 8⟩
private def pos69 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(447517/262144), (17525/32768), (239753/262144), false⟩) (.terminal ⟨(6136135/524288), (1289701/524288), (733909/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (25419/16384), false⟩))
private def neg69 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (1164815/1048576), true⟩) (.terminal ⟨(1356463/1048576), (134977/524288), (148835/131072), true⟩)) (.split (.terminal ⟨(46031/32768), (89093/262144), (1198297/1048576), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (1213571/1048576), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (1234139/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (162575/131072), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1392733/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1510037/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (412647/262144), true⟩))
private theorem checked69 : OrdinaryEvidence p69 domain :=
  .rays pos69 neg69 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row69 : Option (OrdinaryRow domain) :=
  some ⟨p69,checked69⟩


private def p71 : TraceProfile := ⟨⟨11, 7, (21375/65536), (22489/65536), (5601/16384), (-8365532/10000000000), ⟨(35/32), (9/8)⟩⟩, 0, 10, 8⟩
private def pos71 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(1742759/1048576), (532715/1048576), (479731/524288), false⟩) (.terminal ⟨(3539919/1048576), (318943/262144), (294359/262144), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1320643/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1468749/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1627319/1048576), false⟩))
private def neg71 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (580521/524288), true⟩) (.terminal ⟨(1356463/1048576), (134977/524288), (1187377/1048576), true⟩)) (.split (.terminal ⟨(11223/8192), (82525/262144), (596365/524288), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (302657/262144), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (153935/131072), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1298663/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1391451/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (11791/8192), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (825063/524288), true⟩))
private theorem checked71 : OrdinaryEvidence p71 domain :=
  .rays pos71 neg71 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row71 : Option (OrdinaryRow domain) :=
  some ⟨p71,checked71⟩


private def p73 : TraceProfile := ⟨⟨11, 7, (5419/16384), (11227/32768), (11057/32768), (109272095/10000000000), ⟨(71/64), (73/64)⟩⟩, 0, 10, 8⟩
private def pos73 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(1758321/1048576), (542037/1048576), (959261/1048576), false⟩) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1320055/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1468439/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1627151/1048576), false⟩))
private def neg73 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (290577/262144), true⟩) (.terminal ⟨(1356463/1048576), (134977/524288), (297121/262144), true⟩)) (.split (.terminal ⟨(724215/524288), (84685/262144), (597293/524288), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (605807/524288), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (616185/524288), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1299311/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1391879/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1509511/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (206285/131072), true⟩))
private theorem checked73 : OrdinaryEvidence p73 domain :=
  .rays pos73 neg73 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row73 : Option (OrdinaryRow domain) :=
  some ⟨p73,checked73⟩


private def p80 : TraceProfile := ⟨⟨11, 7, (23031/65536), (22255/65536), (20851/65536), (544777009/10000000000), ⟨(19/16), (77/64)⟩⟩, 0, 10, 8⟩
private def pos80 : OrdinaryRays.Certificate := (.terminal ⟨(1829879/1048576), (583865/1048576), (480361/524288), false⟩)
private def neg80 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (1168517/1048576), true⟩) (.terminal ⟨(1356463/1048576), (134977/524288), (149241/131072), true⟩)) (.split (.terminal ⟨(1500957/1048576), (376093/1048576), (1203183/1048576), true⟩) (.terminal ⟨(860217/524288), (129799/262144), (152059/131072), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (1236763/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (162815/131072), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1394009/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1510823/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1651049/1048576), true⟩))
private theorem checked80 : OrdinaryEvidence p80 domain :=
  .rays pos80 neg80 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row80 : Option (OrdinaryRow domain) :=
  some ⟨p80,checked80⟩


private def p82 : TraceProfile := ⟨⟨11, 7, (33761/65536), (16369/65536), (20313/65536), (418154660/10000000000), ⟨(39/32), (79/64)⟩⟩, 0, 10, 8⟩
private def pos82 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(339085/262144), (269859/1048576), (175019/262144), false⟩) (.terminal ⟨(2039255/1048576), (348731/524288), (998589/1048576), false⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (503521/524288), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1169087/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1316499/1048576), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (733285/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (50817/32768), false⟩))
private def neg82 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(405499/524288), (-269403/1048576), (578537/524288), true⟩) (.terminal ⟨(124123/131072), (-57119/1048576), (292741/262144), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1196089/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (1238495/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1303791/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1394855/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1511345/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (412839/262144), true⟩))
private theorem checked82 : OrdinaryEvidence p82 domain :=
  .rays pos82 neg82 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row82 : Option (OrdinaryRow domain) :=
  some ⟨p82,checked82⟩


private def p85 : TraceProfile := ⟨⟨11, 7, (34191/65536), (8163/32768), (20049/65536), (513987033/10000000000), ⟨(79/64), (5/4)⟩⟩, 0, 10, 8⟩
private def pos85 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(2057627/1048576), (706867/1048576), (499485/524288), false⟩) (.terminal ⟨(130283/65536), (720487/1048576), (1961/2048), false⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1167865/1048576), false⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (328975/262144), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1466257/1048576), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (1625975/1048576), false⟩))
private def neg85 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(314599/524288), (-523/1024), (1143517/1048576), true⟩) (.terminal ⟨(202765/262144), (-134661/524288), (1158371/1048576), true⟩)) (.terminal ⟨(124123/131072), (-57119/1048576), (1172167/1048576), true⟩)) (.terminal ⟨(42401/32768), (270239/1048576), (1197149/1048576), true⟩)) (.terminal ⟨(130283/65536), (720487/1048576), (1239355/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (1304423/1048576), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1395277/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (755803/524288), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (825755/524288), true⟩))
private theorem checked85 : OrdinaryEvidence p85 domain :=
  .rays pos85 neg85 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row85 : Option (OrdinaryRow domain) :=
  some ⟨p85,checked85⟩


private def p94 : TraceProfile := ⟨⟨11, 7, (22429/65536), (1397/4096), (21403/65536), (309006796/10000000000), ⟨(37/32), (75/64)⟩⟩, 0, 10, 8⟩
private def pos94 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(448517/262144), (563141/1048576), (479993/524288), false⟩) (.terminal ⟨(6450703/1048576), (1905007/1048576), (329719/262144), false⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (733909/524288), false⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (25419/16384), false⟩))
private def neg94 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(496369/524288), (-57379/1048576), (1166057/1048576), true⟩) (.terminal ⟨(1356463/1048576), (134977/524288), (148971/131072), true⟩)) (.split (.split (.terminal ⟨(737813/524288), (179123/524288), (1199513/1048576), true⟩) (.terminal ⟨(769255/524288), (402005/1048576), (601741/524288), true⟩)) (.terminal ⟨(860217/524288), (129799/262144), (1214543/1048576), true⟩))) (.terminal ⟨(130283/65536), (720487/1048576), (1235017/1048576), true⟩)) (.terminal ⟨(3539919/1048576), (318943/262144), (650621/524288), true⟩)) (.terminal ⟨(6450703/1048576), (1905007/1048576), (1393159/1048576), true⟩)) (.terminal ⟨(6136135/524288), (1289701/524288), (1510299/1048576), true⟩)) (.terminal ⟨(5978851/262144), (204937/65536), (825371/524288), true⟩))
private theorem checked94 : OrdinaryEvidence p94 domain :=
  .rays pos94 neg94 rfl (by decide +kernel) (by decide) (by decide)
    (OrdinaryRays.Certificate.of_fast (by decide +kernel)) (OrdinaryRays.Certificate.of_fast (by decide +kernel))
private def row94 : Option (OrdinaryRow domain) :=
  some ⟨p94,checked94⟩


def rowsPart00 (id : ℕ) : Option (OrdinaryRow domain) :=
  (if id<34 then (if id<17 then (if id<9 then (if id<3 then (if id<2 then (if id=1 then row1 else none) else (if id=2 then row2 else none)) else (if id<5 then (if id=3 then row3 else none) else (if id<8 then (if id=5 then row5 else none) else (if id=8 then row8 else none)))) else (if id<13 then (if id<10 then (if id=9 then row9 else none) else (if id<12 then (if id=10 then row10 else none) else (if id=12 then row12 else none))) else (if id<15 then (if id=13 then row13 else none) else (if id<16 then (if id=15 then row15 else none) else (if id=16 then row16 else none))))) else (if id<23 then (if id<20 then (if id<18 then (if id=17 then row17 else none) else (if id<19 then (if id=18 then row18 else none) else (if id=19 then row19 else none))) else (if id<21 then (if id=20 then row20 else none) else (if id<22 then (if id=21 then row21 else none) else (if id=22 then row22 else none)))) else (if id<31 then (if id<25 then (if id=23 then row23 else none) else (if id<26 then (if id=25 then row25 else none) else (if id=26 then row26 else none))) else (if id<32 then (if id=31 then row31 else none) else (if id<33 then (if id=32 then row32 else none) else (if id=33 then row33 else none)))))) else (if id<51 then (if id<40 then (if id<36 then (if id<35 then (if id=34 then row34 else none) else (if id=35 then row35 else none)) else (if id<37 then (if id=36 then row36 else none) else (if id<38 then (if id=37 then row37 else none) else (if id=38 then row38 else none)))) else (if id<46 then (if id<42 then (if id=40 then row40 else none) else (if id<44 then (if id=42 then row42 else none) else (if id=44 then row44 else none))) else (if id<47 then (if id=46 then row46 else none) else (if id<49 then (if id=47 then row47 else none) else (if id=49 then row49 else none))))) else (if id<71 then (if id<57 then (if id<53 then (if id=51 then row51 else none) else (if id<55 then (if id=53 then row53 else none) else (if id=55 then row55 else none))) else (if id<67 then (if id=57 then row57 else none) else (if id<69 then (if id=67 then row67 else none) else (if id=69 then row69 else none)))) else (if id<82 then (if id<73 then (if id=71 then row71 else none) else (if id<80 then (if id=73 then row73 else none) else (if id=80 then row80 else none))) else (if id<85 then (if id=82 then row82 else none) else (if id<94 then (if id=85 then row85 else none) else (if id=94 then row94 else none)))))))

end Borcea.LowDegreeCover.DeferredOrdinary10
