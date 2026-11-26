import Borcea.OrdinaryRowData

namespace Borcea.LowDegreeCover.Degree5Local

open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def p0 : TraceProfile := ⟨⟨11, 7, (32901/65536), (16449/65536), (20851/65536), (327900540/10000000000), ⟨(75/64), (39/32)⟩⟩, 0, 5, 3⟩
private def pos0 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1005045/524288), (341179/524288), (996123/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (267653/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (37419/32768), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (166257/131072), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (736403/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628455/1048576), false⟩))
private def neg0 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (598143/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1218391/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1256485/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658351/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1402909/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1515539/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652855/1048576), true⟩))
private theorem checked0 : OrdinaryEvidence p0 ⟨1, 45⟩ :=
  .rays pos0 neg0 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1 : TraceProfile := ⟨⟨11, 7, (33761/65536), (16369/65536), (20313/65536), (519553862/10000000000), ⟨(77/64), (5/4)⟩⟩, 0, 5, 3⟩
private def pos1 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(255805/131072), (350575/524288), (498409/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (16663/16384), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1195285/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1328929/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1472195/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628121/1048576), false⟩))
private def neg1 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (599199/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (305071/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1258061/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1317893/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350931/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379013/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (206645/131072), true⟩))
private theorem checked1 : OrdinaryEvidence p1 ⟨1, 45⟩ :=
  .rays pos1 neg1 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p2 : TraceProfile := ⟨⟨11, 7, (30751/65536), (8305/32768), (11129/32768), (-159962749/10000000000), ⟨(35/32), (73/64)⟩⟩, 0, 5, 3⟩
private def pos2 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(960381/524288), (158673/262144), (994677/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1080655/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1202617/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (83303/65536), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1474325/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (203661/131072), false⟩))
private def neg2 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1190907/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1213579/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (626247/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (41053/32768), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350215/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378563/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652091/1048576), true⟩))
private theorem checked2 : OrdinaryEvidence p2 ⟨1, 45⟩ :=
  .rays pos2 neg2 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p3 : TraceProfile := ⟨⟨11, 7, (31611/65536), (16553/65536), (21685/65536), (36566678/10000000000), ⟨(9/8), (75/64)⟩⟩, 0, 5, 3⟩
private def pos3 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(978229/524288), (40875/65536), (995251/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1076705/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1200549/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1331735/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1473719/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628955/1048576), false⟩))
private def neg3 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (298269/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1215517/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (313525/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1314903/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1401681/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1514767/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652397/1048576), true⟩))
private theorem checked3 : OrdinaryEvidence p3 ⟨1, 45⟩ :=
  .rays pos3 neg3 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p4 : TraceProfile := ⟨⟨11, 7, (8505/32768), (16583/65536), (22397/65536), (-592136085/10000000000), ⟨(55/64), (29/32)⟩⟩, 0, 5, 3⟩
private def pos4 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(861781/524288), (521101/1048576), (31373/32768), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (276955/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (152185/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (335255/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (369707/262144), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1631771/1048576), false⟩))
private def neg4 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1428151/1048576), (323955/1048576), (587607/524288), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (1240041/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1304423/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1394601/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1510351/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (824893/524288), true⟩))
private theorem checked4 : OrdinaryEvidence p4 ⟨1, 45⟩ :=
  .rays pos4 neg4 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p5 : TraceProfile := ⟨⟨11, 7, (4403/16384), (4161/16384), (21841/65536), (-383466429/10000000000), ⟨(57/64), (15/16)⟩⟩, 0, 5, 3⟩
private def pos5 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(438693/262144), (269959/524288), (1003647/1048576), false⟩) (.terminal ⟨(442429/262144), (548811/1048576), (15725/16384), false⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1104423/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (151945/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (334987/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184779/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815721/524288), false⟩))
private def neg5 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(45261/32768), (84671/262144), (1178995/1048576), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (1241745/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (652841/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1395445/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (755437/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650095/1048576), true⟩))
private theorem checked5 : OrdinaryEvidence p5 ⟨1, 45⟩ :=
  .rays pos5 neg5 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p6 : TraceProfile := ⟨⟨11, 7, (969/4096), (16325/65536), (23819/65536), (-1116351410/10000000000), ⟨(25/32), (53/64)⟩⟩, 0, 5, 3⟩
private def pos6 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(12883/8192), (59343/131072), (1005299/1048576), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (1480311/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (816297/524288), false⟩))
private def neg6 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(43139/32768), (288333/1048576), (1165641/1048576), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (617859/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (650621/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1392477/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1509037/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (824507/524288), true⟩))
private theorem checked6 : OrdinaryEvidence p6 ⟨1, 45⟩ :=
  .rays pos6 neg6 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p7 : TraceProfile := ⟨⟨11, 7, (8053/32768), (16447/65536), (23245/65536), (-906353496/10000000000), ⟨(13/16), (55/64)⟩⟩, 0, 5, 3⟩
private def pos7 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1678467/1048576), (493301/1048576), (1004687/1048576), false⟩) (.terminal ⟨(442429/262144), (548811/1048576), (127593/131072), false⟩)) (.terminal ⟨(311357/131072), (453611/524288), (556401/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (610163/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1342619/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1479719/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1632265/1048576), false⟩))
private def neg7 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1398797/1048576), (302179/1048576), (18273/16384), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (618729/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (162815/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1393329/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1509563/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1649323/1048576), true⟩))
private theorem checked7 : OrdinaryEvidence p7 ⟨1, 45⟩ :=
  .rays pos7 neg7 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p8 : TraceProfile := ⟨⟨11, 7, (3575/8192), (16699/65536), (23753/65536), (-659598812/10000000000), ⟨(65/64), (17/16)⟩⟩, 0, 5, 3⟩
private def pos8 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(917157/524288), (146601/262144), (993787/1048576), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (603847/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1335605/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1475835/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815059/524288), false⟩))
private def neg8 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1185377/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (604325/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (624213/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1310649/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (174849/131072), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (756479/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1651325/1048576), true⟩))
private theorem checked8 : OrdinaryEvidence p8 ⟨1, 45⟩ :=
  .rays pos8 neg8 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p9 : TraceProfile := ⟨⟨11, 7, (7365/16384), (16673/65536), (23145/65536), (-458343856/10000000000), ⟨(67/64), (35/32)⟩⟩, 0, 5, 3⟩
private def pos9 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(934341/524288), (151467/262144), (497051/524288), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1334507/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (46101/32768), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814893/524288), false⟩))
private def neg9 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (148451/131072), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (302659/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1250063/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1311873/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1399621/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378369/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103227/65536), true⟩))
private theorem checked9 : OrdinaryEvidence p9 ⟨1, 45⟩ :=
  .rays pos9 neg9 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p10 : TraceProfile := ⟨⟨11, 7, (5005/16384), (22593/65536), (23753/65536), (-427318923/10000000000), ⟨(65/64), (17/16)⟩⟩, 0, 5, 3⟩
private def pos10 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(838949/524288), (492945/1048576), (479813/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1090167/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (603847/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1335605/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1475835/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815059/524288), false⟩))
private def neg10 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(75/64), (83155/524288), (586319/524288), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (592693/524288), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (604325/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (624213/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1310649/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (174849/131072), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (756479/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1651325/1048576), true⟩))
private theorem checked10 : OrdinaryEvidence p10 ⟨1, 45⟩ :=
  .rays pos10 neg10 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p11 : TraceProfile := ⟨⟨11, 7, (13225/32768), (8349/32768), (25331/65536), (-1170035742/10000000000), ⟨(15/16), (63/64)⟩⟩, 0, 5, 3⟩
private def pos11 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1750333/1048576), (537263/1048576), (248345/262144), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (549603/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (606323/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1338329/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184667/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815473/524288), false⟩))
private def neg11 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1179689/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1203597/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (311069/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (653779/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (698353/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (755829/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650557/1048576), true⟩))
private theorem checked11 : OrdinaryEvidence p11 ⟨1, 45⟩ :=
  .rays pos11 neg11 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p12 : TraceProfile := ⟨⟨11, 7, (13655/32768), (16711/65536), (12345/32768), (-964720941/10000000000), ⟨(31/32), (65/64)⟩⟩, 0, 5, 3⟩
private def pos12 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(445913/262144), (557035/1048576), (993489/1048576), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (151335/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (334311/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1476737/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1630615/1048576), false⟩))
private def neg12 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (36937/32768), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1205633/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (622973/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (10225/8192), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1397543/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1512179/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103179/65536), true⟩))
private theorem checked12 : OrdinaryEvidence p12 ⟨1, 45⟩ :=
  .rays pos12 neg12 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p13 : TraceProfile := ⟨⟨11, 7, (10311/32768), (11279/32768), (23145/65536), (-205148305/10000000000), ⟨(67/64), (35/32)⟩⟩, 0, 5, 3⟩
private def pos13 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(854325/524288), (511989/1048576), (959135/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1334507/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (46101/32768), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814893/524288), false⟩))
private def neg13 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(75/64), (83155/524288), (1175017/1048576), true⟩) (.terminal ⟨(176359/131072), (38899/131072), (1187733/1048576), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (302659/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1250063/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1311873/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1399621/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378369/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103227/65536), true⟩))
private theorem checked13 : OrdinaryEvidence p13 ⟨1, 45⟩ :=
  .rays pos13 neg13 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p14 : TraceProfile := ⟨⟨11, 7, (18515/65536), (8349/32768), (21025/65536), (-72730334/10000000000), ⟨(15/16), (63/64)⟩⟩, 0, 5, 3⟩
private def pos14 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(901183/524288), (141995/262144), (1003357/1048576), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (606323/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1338329/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184667/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815473/524288), false⟩))
private def neg14 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1480423/1048576), (361649/1048576), (74041/65536), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (311069/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (653779/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (698353/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (755829/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650557/1048576), true⟩))
private theorem checked14 : OrdinaryEvidence p14 ⟨1, 45⟩ :=
  .rays pos14 neg14 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p15 : TraceProfile := ⟨⟨11, 7, (19117/65536), (22609/65536), (12345/32768), (-748558072/10000000000), ⟨(31/32), (65/64)⟩⟩, 0, 5, 3⟩
private def pos15 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(204177/131072), (116193/262144), (960757/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (334311/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1476737/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1630615/1048576), false⟩))
private def neg15 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1356053/1048576), (269637/1048576), (294565/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1205633/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (622973/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (10225/8192), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1397543/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1512179/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103179/65536), true⟩))
private theorem checked15 : OrdinaryEvidence p15 ⟨1, 45⟩ :=
  .rays pos15 neg15 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p16 : TraceProfile := ⟨⟨11, 7, (16773/32768), (8195/32768), (10223/32768), (420986771/10000000000), ⟨(77/64), (79/64)⟩⟩, 0, 5, 3⟩
private def pos16 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(254237/131072), (694703/1048576), (124695/131072), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (534267/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1196349/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1329493/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1472501/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (12721/8192), false⟩))
private def neg16 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (599199/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (305071/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1258061/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1317893/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350931/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379013/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (206645/131072), true⟩))
private theorem checked16 : OrdinaryEvidence p16 ⟨1, 45⟩ :=
  .rays pos16 neg16 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p18 : TraceProfile := ⟨⟨11, 7, (4247/8192), (4087/16384), (20181/65536), (516589866/10000000000), ⟨(39/32), (5/4)⟩⟩, 0, 5, 3⟩
private def pos18 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(256517/131072), (704065/1048576), (997917/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (16663/16384), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1195285/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1328929/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1472195/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628121/1048576), false⟩))
private def neg18 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1199445/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (152653/131072), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (314711/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (659243/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (702065/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379077/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (25833/16384), true⟩))
private theorem checked18 : OrdinaryEvidence p18 ⟨1, 45⟩ :=
  .rays pos18 neg18 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p20 : TraceProfile := ⟨⟨11, 7, (16343/32768), (4117/16384), (5247/16384), (228023303/10000000000), ⟨(75/64), (77/64)⟩⟩, 0, 5, 3⟩
private def pos20 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(249689/131072), (10559/16384), (498431/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1072667/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (299615/262144), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1330617/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (736555/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814311/524288), false⟩))
private def neg20 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (598143/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1218391/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1256485/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658351/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1402909/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1515539/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652855/1048576), true⟩))
private theorem checked20 : OrdinaryEvidence p20 ⟨1, 45⟩ :=
  .rays pos20 neg20 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p22 : TraceProfile := ⟨⟨11, 7, (8279/16384), (8215/32768), (20715/65536), (324799794/10000000000), ⟨(19/16), (39/32)⟩⟩, 0, 5, 3⟩
private def pos22 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(503887/262144), (685201/1048576), (997181/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (267653/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (37419/32768), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (166257/131072), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (736403/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628455/1048576), false⟩))
private def neg22 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1197345/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1219339/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1257275/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658649/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1403317/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378949/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103313/65536), true⟩))
private theorem checked22 : OrdinaryEvidence p22 ⟨1, 45⟩ :=
  .rays pos22 neg22 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p24 : TraceProfile := ⟨⟨11, 7, (7849/16384), (2071/8192), (21827/65536), (-65335640/10000000000), ⟨(9/8), (37/32)⟩⟩, 0, 5, 3⟩
private def pos24 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(971891/524288), (40449/65536), (995973/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1078691/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (600793/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (333073/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (737011/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814561/524288), false⟩))
private def neg24 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (298269/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1215517/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (313525/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1314903/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1401681/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1514767/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652397/1048576), true⟩))
private theorem checked24 : OrdinaryEvidence p24 ⟨1, 45⟩ :=
  .rays pos24 neg24 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p26 : TraceProfile := ⟨⟨11, 7, (15913/32768), (16537/65536), (21543/65536), (33049175/10000000000), ⟨(73/64), (75/64)⟩⟩, 0, 5, 3⟩
private def pos26 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(442307/262144), (548521/1048576), (953843/1048576), false⟩) (.terminal ⟨(980831/524288), (328393/524288), (124533/131072), false⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1076705/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1200549/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1331735/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1473719/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628955/1048576), false⟩))
private def neg26 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (149269/131072), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (38015/32768), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (627449/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1315505/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1402091/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1515025/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (826275/524288), true⟩))
private theorem checked26 : OrdinaryEvidence p26 ⟨1, 45⟩ :=
  .rays pos26 neg26 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p28 : TraceProfile := ⟨⟨11, 7, (16859/65536), (4141/16384), (22537/65536), (-699818581/10000000000), ⟨(55/64), (57/64)⟩⟩, 0, 5, 3⟩
private def pos28 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1712681/1048576), (128615/262144), (1004953/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (138687/131072), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1218433/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (670777/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1479125/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (25499/16384), false⟩))
private def neg28 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1419715/1048576), (317743/1048576), (1174605/1048576), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (1240041/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1304423/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1394601/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1510351/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (824893/524288), true⟩))
private theorem checked28 : OrdinaryEvidence p28 ⟨1, 45⟩ :=
  .rays pos28 neg28 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p30 : TraceProfile := ⟨⟨11, 7, (2145/8192), (2075/8192), (22257/65536), (-594841377/10000000000), ⟨(7/8), (29/32)⟩⟩, 0, 5, 3⟩
private def pos30 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(864063/524288), (261937/524288), (251195/262144), false⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1012285/1048576), false⟩)) (.terminal ⟨(311357/131072), (453611/524288), (276955/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (152185/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (335255/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (369707/262144), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1631771/1048576), false⟩))
private def neg30 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(714967/524288), (20329/65536), (1176519/1048576), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (1240895/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (652527/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (87189/65536), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1510613/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1649941/1048576), true⟩))
private theorem checked30 : OrdinaryEvidence p30 ⟨1, 45⟩ :=
  .rays pos30 neg30 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p32 : TraceProfile := ⟨⟨11, 7, (17461/65536), (22501/65536), (26481/65536), (-1410743126/10000000000), ⟨(57/64), (59/64)⟩⟩, 0, 5, 3⟩
private def pos32 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1550809/1048576), (205177/524288), (964503/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1106129/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (608261/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (335121/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (739265/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815803/524288), false⟩))
private def neg32 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1297175/1048576), (223091/1048576), (292001/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1200503/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1241745/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (652841/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1395445/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (755437/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650095/1048576), true⟩))
private theorem checked32 : OrdinaryEvidence p32 ⟨1, 45⟩ :=
  .rays pos32 neg32 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p33 : TraceProfile := ⟨⟨11, 7, (8881/32768), (22535/65536), (26149/65536), (-1300384063/10000000000), ⟨(29/32), (15/16)⟩⟩, 0, 5, 3⟩
private def pos33 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(1564975/1048576), (419889/1048576), (963979/1048576), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (151945/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (334987/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184779/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815721/524288), false⟩))
private def neg33 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1307041/1048576), (57759/262144), (584979/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (300385/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (38831/32768), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1306309/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (697933/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (47223/32768), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650249/1048576), true⟩))
private theorem checked33 : OrdinaryEvidence p33 ⟨1, 45⟩ :=
  .rays pos33 neg33 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p36 : TraceProfile := ⟨⟨11, 7, (4403/16384), (22519/65536), (26315/65536), (-1417554673/10000000000), ⟨(29/32), (59/64)⟩⟩, 0, 5, 3⟩
private def pos36 : OrdinaryRays.Certificate := (.split (.terminal ⟨(1554639/1048576), (412941/1048576), (241351/262144), false⟩) (.terminal ⟨(24125053/1048576), (205509/65536), (815803/524288), false⟩))
private def neg36 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(324683/262144), (224349/1048576), (584671/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (300385/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (38831/32768), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1306309/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (697933/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (47223/32768), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650249/1048576), true⟩))
private theorem checked36 : OrdinaryEvidence p36 ⟨1, 45⟩ :=
  .rays pos36 neg36 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p38 : TraceProfile := ⟨⟨11, 7, (17913/65536), (11275/32768), (203/512), (-1306838298/10000000000), ⟨(59/64), (15/16)⟩⟩, 0, 5, 3⟩
private def pos38 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(784275/524288), (211141/524288), (964823/1048576), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (151945/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (334987/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184779/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815721/524288), false⟩))
private def neg38 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(654159/524288), (58015/262144), (1171261/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1202571/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (310859/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1306935/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1396287/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1511397/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650403/1048576), true⟩))
private theorem checked38 : OrdinaryEvidence p38 ⟨1, 45⟩ :=
  .rays pos38 neg38 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p39 : TraceProfile := ⟨⟨11, 7, (8505/32768), (22435/65536), (3373/8192), (-1640119228/10000000000), ⟨(7/8), (57/64)⟩⟩, 0, 5, 3⟩
private def pos39 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(763317/524288), (393879/1048576), (966517/1048576), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (1479125/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (25499/16384), false⟩))
private def neg39 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1279735/1048576), (104449/524288), (582729/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1199461/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1240895/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (652527/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (87189/65536), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1510613/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1649941/1048576), true⟩))
private theorem checked39 : OrdinaryEvidence p39 ⟨1, 45⟩ :=
  .rays pos39 neg39 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p40 : TraceProfile := ⟨⟨11, 7, (2145/8192), (22459/65536), (26815/65536), (-1521393011/10000000000), ⟨(7/8), (29/32)⟩⟩, 0, 5, 3⟩
private def pos40 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(768489/524288), (6265/16384), (60319/65536), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (276955/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (152185/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (335255/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (369707/262144), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1631771/1048576), false⟩))
private def neg40 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(643983/524288), (53905/262144), (1166081/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1199461/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1240895/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (652527/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (87189/65536), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1510613/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1649941/1048576), true⟩))
private theorem checked40 : OrdinaryEvidence p40 ⟨1, 45⟩ :=
  .rays pos40 neg40 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p41 : TraceProfile := ⟨⟨11, 7, (16709/65536), (11191/32768), (13661/32768), (-1751999053/10000000000), ⟨(55/64), (7/8)⟩⟩, 0, 5, 3⟩
private def pos41 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(756567/524288), (192283/524288), (241797/262144), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (609691/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1342087/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (739711/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1632101/1048576), false⟩))
private def neg41 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1270525/1048576), (50331/262144), (1163509/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1198413/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1240041/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1304423/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1394601/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1510351/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (824893/524288), true⟩))
private theorem checked41 : OrdinaryEvidence p41 ⟨1, 45⟩ :=
  .rays pos41 neg41 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p44 : TraceProfile := ⟨⟨11, 7, (10763/32768), (8305/32768), (9237/32768), (938664480/10000000000), ⟨(35/32), (73/64)⟩⟩, 0, 5, 3⟩
private def pos44 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1969265/1048576), (330421/524288), (1003925/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1080655/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1202617/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (83303/65536), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1474325/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (203661/131072), false⟩))
private def neg44 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1599273/1048576), (442621/1048576), (75199/65536), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (626247/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (41053/32768), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350215/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378563/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652091/1048576), true⟩))
private theorem checked44 : OrdinaryEvidence p44 ⟨1, 45⟩ :=
  .rays pos44 neg44 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p45 : TraceProfile := ⟨⟨11, 7, (23031/65536), (16449/65536), (8653/32768), (1427119071/10000000000), ⟨(75/64), (39/32)⟩⟩, 0, 5, 3⟩
private def pos45 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(2056845/1048576), (176617/262144), (251243/262144), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (267653/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (37419/32768), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (166257/131072), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (736403/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628455/1048576), false⟩))
private def neg45 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1665313/1048576), (485051/1048576), (606119/524288), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (1256485/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658351/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1402909/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1515539/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652855/1048576), true⟩))
private theorem checked45 : OrdinaryEvidence p45 ⟨1, 45⟩ :=
  .rays pos45 neg45 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p46 : TraceProfile := ⟨⟨11, 7, (23633/65536), (16369/65536), (4215/16384), (1618999962/10000000000), ⟨(77/64), (5/4)⟩⟩, 0, 5, 3⟩
private def pos46 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(130793/65536), (90573/131072), (502769/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (16663/16384), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1195285/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1328929/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1472195/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628121/1048576), false⟩))
private def neg46 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1693061/1048576), (502379/1048576), (1215827/1048576), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (1258061/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1317893/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350931/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379013/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (206645/131072), true⟩))
private theorem checked46 : OrdinaryEvidence p46 ⟨1, 45⟩ :=
  .rays pos46 neg46 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p47 : TraceProfile := ⟨⟨11, 7, (21977/65536), (1401/4096), (21827/65536), (227371050/10000000000), ⟨(9/8), (37/32)⟩⟩, 0, 5, 3⟩
private def pos47 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(887225/524288), (137903/262144), (959199/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (333073/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (737011/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814561/524288), false⟩))
private def neg47 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1228739/1048576), (83129/524288), (1180835/1048576), true⟩) (.terminal ⟨(1408963/1048576), (77443/262144), (74567/65536), true⟩)) (.terminal ⟨(1460585/1048576), (347503/1048576), (598221/524288), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1215517/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (313525/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1314903/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1401681/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1514767/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652397/1048576), true⟩))
private theorem checked47 : OrdinaryEvidence p47 ⟨1, 45⟩ :=
  .rays pos47 neg47 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p48 : TraceProfile := ⟨⟨11, 7, (1383/4096), (16553/65536), (8999/32768), (1135560990/10000000000), ⟨(9/8), (75/64)⟩⟩, 0, 5, 3⟩
private def pos48 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1001997/524288), (679173/1048576), (1004289/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1076705/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1200549/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1331735/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1473719/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628955/1048576), false⟩))
private def neg48 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(812695/524288), (459607/1048576), (301709/262144), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (313525/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1314903/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1401681/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1514767/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652397/1048576), true⟩))
private theorem checked48 : OrdinaryEvidence p48 ⟨1, 45⟩ :=
  .rays pos48 neg48 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p49 : TraceProfile := ⟨⟨11, 7, (11139/32768), (11187/32768), (21543/65536), (345559398/10000000000), ⟨(73/64), (75/64)⟩⟩, 0, 5, 3⟩
private def pos49 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(1789167/1048576), (560273/1048576), (119849/131072), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1331735/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1473719/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628955/1048576), false⟩))
private def neg49 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1228739/1048576), (83129/524288), (295495/262144), true⟩) (.terminal ⟨(1408963/1048576), (77443/262144), (298537/262144), true⟩)) (.terminal ⟨(1473037/1048576), (89101/262144), (299575/262144), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (38015/32768), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (627449/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1315505/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1402091/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1515025/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (826275/524288), true⟩))
private theorem checked49 : OrdinaryEvidence p49 ⟨1, 45⟩ :=
  .rays pos49 neg49 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p50 : TraceProfile := ⟨⟨11, 7, (715/2048), (4117/16384), (4355/16384), (1331722497/10000000000), ⟨(75/64), (77/64)⟩⟩, 0, 5, 3⟩
private def pos50 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(442307/262144), (548521/1048576), (945357/1048576), false⟩) (.terminal ⟨(2044409/1048576), (700109/1048576), (502849/524288), false⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1072667/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (299615/262144), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1330617/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (736555/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814311/524288), false⟩))
private def neg50 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(827679/524288), (119691/262144), (1211641/1048576), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (1256485/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658351/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1402909/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1515539/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652855/1048576), true⟩))
private theorem checked50 : OrdinaryEvidence p50 ⟨1, 45⟩ :=
  .rays pos50 neg50 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p51 : TraceProfile := ⟨⟨11, 7, (23181/65536), (8215/32768), (17193/65536), (1428638553/10000000000), ⟨(19/16), (39/32)⟩⟩, 0, 5, 3⟩
private def pos51 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(515523/262144), (177285/262144), (62871/65536), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (267653/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (37419/32768), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (166257/131072), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (736403/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628455/1048576), false⟩))
private def neg51 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(834457/524288), (121829/262144), (606715/524288), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (1257275/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658649/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1403317/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378949/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103313/65536), true⟩))
private theorem checked51 : OrdinaryEvidence p51 ⟨1, 45⟩ :=
  .rays pos51 neg51 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p52 : TraceProfile := ⟨⟨11, 7, (11741/32768), (8195/32768), (8485/32768), (1524909424/10000000000), ⟨(77/64), (79/64)⟩⟩, 0, 5, 3⟩
private def pos52 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(2080155/1048576), (718285/1048576), (251561/262144), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1329493/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1472501/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (12721/8192), false⟩))
private def neg52 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1683009/1048576), (248067/524288), (1215235/1048576), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (1258061/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1317893/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350931/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379013/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (206645/131072), true⟩))
private theorem checked52 : OrdinaryEvidence p52 ⟨1, 45⟩ :=
  .rays pos52 neg52 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p53 : TraceProfile := ⟨⟨11, 7, (23783/65536), (4087/16384), (8375/32768), (1620638687/10000000000), ⟨(39/32), (5/4)⟩⟩, 0, 5, 3⟩
private def pos53 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(1049103/524288), (727345/1048576), (251637/262144), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (1195285/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1328929/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1472195/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628121/1048576), false⟩))
private def neg53 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(848417/524288), (504713/1048576), (76063/65536), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (314711/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (659243/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (702065/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379077/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (25833/16384), true⟩))
private theorem checked53 : OrdinaryEvidence p53 ⟨1, 45⟩ :=
  .rays pos53 neg53 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p54 : TraceProfile := ⟨⟨11, 7, (4591/16384), (2823/8192), (25493/65536), (-1080385466/10000000000), ⟨(15/16), (31/32)⟩⟩, 0, 5, 3⟩
private def pos54 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(1593531/1048576), (219425/524288), (962979/1048576), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (1477635/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1631111/1048576), false⟩))
private def neg54 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1326831/1048576), (123397/524288), (1173811/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1203597/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (311069/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (653779/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (698353/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (755829/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650557/1048576), true⟩))
private theorem checked54 : OrdinaryEvidence p54 ⟨1, 45⟩ :=
  .rays pos54 neg54 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p56 : TraceProfile := ⟨⟨11, 7, (18665/65536), (22599/65536), (12585/32768), (-971133851/10000000000), ⟨(61/64), (63/64)⟩⟩, 0, 5, 3⟩
private def pos56 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(804041/524288), (448381/1048576), (481271/524288), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (606323/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1338329/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184667/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815473/524288), false⟩))
private def neg56 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1336983/1048576), (127393/524288), (73483/65536), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (602309/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (155639/131072), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (327045/262144), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1397125/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1511919/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650711/1048576), true⟩))
private theorem checked56 : OrdinaryEvidence p56 ⟨1, 45⟩ :=
  .rays pos56 neg56 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p58 : TraceProfile := ⟨⟨11, 7, (9107/32768), (11287/32768), (3207/8192), (-1196548560/10000000000), ⟨(15/16), (61/64)⟩⟩, 0, 5, 3⟩
private def pos58 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1582661/1048576), (431673/1048576), (964287/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (275675/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (607297/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1339409/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (738967/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (407819/262144), false⟩))
private def neg58 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1318311/1048576), (240039/1048576), (1173191/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1203597/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (311069/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (653779/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (698353/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (755829/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650557/1048576), true⟩))
private theorem checked58 : OrdinaryEvidence p58 ⟨1, 45⟩ :=
  .rays pos58 neg58 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p60 : TraceProfile := ⟨⟨11, 7, (18515/65536), (353/1024), (25331/65536), (-1086680284/10000000000), ⟨(61/64), (31/32)⟩⟩, 0, 5, 3⟩
private def pos60 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1597121/1048576), (441209/1048576), (120479/131072), false⟩) (.terminal ⟨(442429/262144), (548811/1048576), (500151/524288), false⟩)) (.terminal ⟨(311357/131072), (453611/524288), (550481/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (606811/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (669435/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1477635/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1631111/1048576), false⟩))
private def neg60 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1328447/1048576), (124035/524288), (1175113/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (602309/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (155639/131072), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (327045/262144), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1397125/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1511919/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650711/1048576), true⟩))
private theorem checked60 : OrdinaryEvidence p60 ⟨1, 45⟩ :=
  .rays pos60 neg60 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p62 : TraceProfile := ⟨⟨11, 7, (18967/65536), (22607/65536), (24849/65536), (-862330918/10000000000), ⟨(31/32), 1⟩⟩, 0, 5, 3⟩
private def pos62 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(50705/32768), (114445/262144), (962087/1048576), false⟩) (.terminal ⟨(442429/262144), (548811/1048576), (248493/262144), false⟩)) (.terminal ⟨(311357/131072), (453611/524288), (548717/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1211665/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1337787/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1477037/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1630781/1048576), false⟩))
private def neg62 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1347263/1048576), (131409/524288), (1177635/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1205633/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (622973/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (10225/8192), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1397543/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1512179/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103179/65536), true⟩))
private theorem checked62 : OrdinaryEvidence p62 ⟨1, 45⟩ :=
  .rays pos62 neg62 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p64 : TraceProfile := ⟨⟨11, 7, (4817/16384), (11305/32768), (6133/16384), (-754049327/10000000000), ⟨(63/64), (65/64)⟩⟩, 0, 5, 3⟩
private def pos64 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(1637135/1048576), (467157/1048576), (961653/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (334311/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1476737/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1630615/1048576), false⟩))
private def neg64 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1357937/1048576), (271093/1048576), (36861/32768), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (301661/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (155847/131072), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (654709/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (174745/131072), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1512439/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (825509/524288), true⟩))
private theorem checked64 : OrdinaryEvidence p64 ⟨1, 45⟩ :=
  .rays pos64 neg64 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p67 : TraceProfile := ⟨⟨11, 7, (19117/65536), (22609/65536), (12345/32768), (-867896771/10000000000), ⟨(63/64), 1⟩⟩, 0, 5, 3⟩
private def pos67 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(1626465/1048576), (115075/262144), (963019/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1337787/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1477037/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1630781/1048576), false⟩))
private def neg67 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1349147/1048576), (264283/1048576), (294733/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (301661/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (155847/131072), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (654709/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (174745/131072), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1512439/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (825509/524288), true⟩))
private theorem checked67 : OrdinaryEvidence p67 ⟨1, 45⟩ :=
  .rays pos67 neg67 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def rowsPart01 : Nat → Option (OrdinaryRow ⟨1, 45⟩)
  | 0 => some ⟨p0, checked0⟩
  | 1 => some ⟨p1, checked1⟩
  | 2 => some ⟨p2, checked2⟩
  | 3 => some ⟨p3, checked3⟩
  | 4 => some ⟨p4, checked4⟩
  | 5 => some ⟨p5, checked5⟩
  | 6 => some ⟨p6, checked6⟩
  | 7 => some ⟨p7, checked7⟩
  | 8 => some ⟨p8, checked8⟩
  | 9 => some ⟨p9, checked9⟩
  | 10 => some ⟨p10, checked10⟩
  | 11 => some ⟨p11, checked11⟩
  | 12 => some ⟨p12, checked12⟩
  | 13 => some ⟨p13, checked13⟩
  | 14 => some ⟨p14, checked14⟩
  | 15 => some ⟨p15, checked15⟩
  | 16 => some ⟨p16, checked16⟩
  | 18 => some ⟨p18, checked18⟩
  | 20 => some ⟨p20, checked20⟩
  | 22 => some ⟨p22, checked22⟩
  | 24 => some ⟨p24, checked24⟩
  | 26 => some ⟨p26, checked26⟩
  | 28 => some ⟨p28, checked28⟩
  | 30 => some ⟨p30, checked30⟩
  | 32 => some ⟨p32, checked32⟩
  | 33 => some ⟨p33, checked33⟩
  | 36 => some ⟨p36, checked36⟩
  | 38 => some ⟨p38, checked38⟩
  | 39 => some ⟨p39, checked39⟩
  | 40 => some ⟨p40, checked40⟩
  | 41 => some ⟨p41, checked41⟩
  | 44 => some ⟨p44, checked44⟩
  | 45 => some ⟨p45, checked45⟩
  | 46 => some ⟨p46, checked46⟩
  | 47 => some ⟨p47, checked47⟩
  | 48 => some ⟨p48, checked48⟩
  | 49 => some ⟨p49, checked49⟩
  | 50 => some ⟨p50, checked50⟩
  | 51 => some ⟨p51, checked51⟩
  | 52 => some ⟨p52, checked52⟩
  | 53 => some ⟨p53, checked53⟩
  | 54 => some ⟨p54, checked54⟩
  | 56 => some ⟨p56, checked56⟩
  | 58 => some ⟨p58, checked58⟩
  | 60 => some ⟨p60, checked60⟩
  | 62 => some ⟨p62, checked62⟩
  | 64 => some ⟨p64, checked64⟩
  | 67 => some ⟨p67, checked67⟩
  | _ => none

end Borcea.LowDegreeCover.Degree5Local
