import Borcea.OrdinaryRowData

namespace Borcea.LowDegreeCover.Degree6Ordinary

open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def p0 : TraceProfile := ⟨⟨11, 7, (3575/8192), (16699/65536), (23753/65536), (-659598812/10000000000), ⟨(65/64), (17/16)⟩⟩, 0, 6, 4⟩
private def pos0 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(917157/524288), (146601/262144), (993787/1048576), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (603847/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1335605/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1475835/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815059/524288), false⟩))
private def neg0 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1185377/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (604325/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (624213/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1310649/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (174849/131072), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (756479/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1651325/1048576), true⟩))
private theorem checked0 : OrdinaryEvidence p0 ⟨1, 45⟩ :=
  .rays pos0 neg0 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p1 : TraceProfile := ⟨⟨11, 7, (7365/16384), (16673/65536), (23145/65536), (-458343856/10000000000), ⟨(67/64), (35/32)⟩⟩, 0, 6, 4⟩
private def pos1 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(934341/524288), (151467/262144), (497051/524288), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1334507/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (46101/32768), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814893/524288), false⟩))
private def neg1 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (148451/131072), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (302659/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1250063/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1311873/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1399621/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378369/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103227/65536), true⟩))
private theorem checked1 : OrdinaryEvidence p1 ⟨1, 45⟩ :=
  .rays pos1 neg1 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p2 : TraceProfile := ⟨⟨11, 7, (30751/65536), (8305/32768), (11129/32768), (-159962749/10000000000), ⟨(35/32), (73/64)⟩⟩, 0, 6, 4⟩
private def pos2 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(960381/524288), (158673/262144), (994677/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1080655/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1202617/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (83303/65536), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1474325/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (203661/131072), false⟩))
private def neg2 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1190907/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1213579/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (626247/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (41053/32768), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350215/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378563/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652091/1048576), true⟩))
private theorem checked2 : OrdinaryEvidence p2 ⟨1, 45⟩ :=
  .rays pos2 neg2 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p3 : TraceProfile := ⟨⟨11, 7, (31611/65536), (16553/65536), (21685/65536), (36566678/10000000000), ⟨(9/8), (75/64)⟩⟩, 0, 6, 4⟩
private def pos3 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(978229/524288), (40875/65536), (995251/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1076705/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1200549/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1331735/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1473719/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628955/1048576), false⟩))
private def neg3 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (298269/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1215517/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (313525/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1314903/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1401681/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1514767/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652397/1048576), true⟩))
private theorem checked3 : OrdinaryEvidence p3 ⟨1, 45⟩ :=
  .rays pos3 neg3 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p4 : TraceProfile := ⟨⟨11, 7, (32901/65536), (16449/65536), (20851/65536), (327900540/10000000000), ⟨(75/64), (39/32)⟩⟩, 0, 6, 4⟩
private def pos4 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1005045/524288), (341179/524288), (996123/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (267653/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (37419/32768), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (166257/131072), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (736403/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628455/1048576), false⟩))
private def neg4 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (598143/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1218391/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1256485/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658351/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1402909/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1515539/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652855/1048576), true⟩))
private theorem checked4 : OrdinaryEvidence p4 ⟨1, 45⟩ :=
  .rays pos4 neg4 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p5 : TraceProfile := ⟨⟨11, 7, (33761/65536), (16369/65536), (20313/65536), (519553862/10000000000), ⟨(77/64), (5/4)⟩⟩, 0, 6, 4⟩
private def pos5 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(255805/131072), (350575/524288), (498409/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (16663/16384), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1195285/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1328929/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1472195/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628121/1048576), false⟩))
private def neg5 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (599199/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (305071/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1258061/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1317893/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350931/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379013/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (206645/131072), true⟩))
private theorem checked5 : OrdinaryEvidence p5 ⟨1, 45⟩ :=
  .rays pos5 neg5 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p6 : TraceProfile := ⟨⟨11, 7, (5005/16384), (22593/65536), (23753/65536), (-427318923/10000000000), ⟨(65/64), (17/16)⟩⟩, 0, 6, 4⟩
private def pos6 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(838949/524288), (492945/1048576), (479813/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1090167/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (603847/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1335605/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1475835/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815059/524288), false⟩))
private def neg6 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(75/64), (83155/524288), (586319/524288), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (592693/524288), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (604325/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (624213/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1310649/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (174849/131072), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (756479/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1651325/1048576), true⟩))
private theorem checked6 : OrdinaryEvidence p6 ⟨1, 45⟩ :=
  .rays pos6 neg6 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p7 : TraceProfile := ⟨⟨11, 7, (10311/32768), (11279/32768), (23145/65536), (-205148305/10000000000), ⟨(67/64), (35/32)⟩⟩, 0, 6, 4⟩
private def pos7 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(854325/524288), (511989/1048576), (959135/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1334507/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (46101/32768), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814893/524288), false⟩))
private def neg7 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(75/64), (83155/524288), (1175017/1048576), true⟩) (.terminal ⟨(176359/131072), (38899/131072), (1187733/1048576), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (302659/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1250063/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1311873/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1399621/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378369/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103227/65536), true⟩))
private theorem checked7 : OrdinaryEvidence p7 ⟨1, 45⟩ :=
  .rays pos7 neg7 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p8 : TraceProfile := ⟨⟨11, 7, (7849/16384), (2071/8192), (21827/65536), (-65335640/10000000000), ⟨(9/8), (37/32)⟩⟩, 0, 6, 4⟩
private def pos8 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(971891/524288), (40449/65536), (995973/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1078691/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (600793/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (333073/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (737011/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814561/524288), false⟩))
private def neg8 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (298269/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1215517/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (313525/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1314903/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1401681/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1514767/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652397/1048576), true⟩))
private theorem checked8 : OrdinaryEvidence p8 ⟨1, 45⟩ :=
  .rays pos8 neg8 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p10 : TraceProfile := ⟨⟨11, 7, (15913/32768), (16537/65536), (21543/65536), (33049175/10000000000), ⟨(73/64), (75/64)⟩⟩, 0, 6, 4⟩
private def pos10 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(442307/262144), (548521/1048576), (953843/1048576), false⟩) (.terminal ⟨(980831/524288), (328393/524288), (124533/131072), false⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1076705/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1200549/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1331735/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1473719/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628955/1048576), false⟩))
private def neg10 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (149269/131072), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (38015/32768), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (627449/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1315505/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1402091/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1515025/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (826275/524288), true⟩))
private theorem checked10 : OrdinaryEvidence p10 ⟨1, 45⟩ :=
  .rays pos10 neg10 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p12 : TraceProfile := ⟨⟨11, 7, (16343/32768), (4117/16384), (5247/16384), (228023303/10000000000), ⟨(75/64), (77/64)⟩⟩, 0, 6, 4⟩
private def pos12 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(249689/131072), (10559/16384), (498431/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1072667/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (299615/262144), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1330617/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (736555/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814311/524288), false⟩))
private def neg12 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (598143/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1218391/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1256485/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658351/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1402909/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1515539/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652855/1048576), true⟩))
private theorem checked12 : OrdinaryEvidence p12 ⟨1, 45⟩ :=
  .rays pos12 neg12 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p14 : TraceProfile := ⟨⟨11, 7, (8279/16384), (8215/32768), (20715/65536), (324799794/10000000000), ⟨(19/16), (39/32)⟩⟩, 0, 6, 4⟩
private def pos14 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(503887/262144), (685201/1048576), (997181/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (267653/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (37419/32768), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (166257/131072), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (736403/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628455/1048576), false⟩))
private def neg14 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1197345/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1219339/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1257275/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658649/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1403317/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378949/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103313/65536), true⟩))
private theorem checked14 : OrdinaryEvidence p14 ⟨1, 45⟩ :=
  .rays pos14 neg14 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p16 : TraceProfile := ⟨⟨11, 7, (16773/32768), (8195/32768), (10223/32768), (420986771/10000000000), ⟨(77/64), (79/64)⟩⟩, 0, 6, 4⟩
private def pos16 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(254237/131072), (694703/1048576), (124695/131072), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (534267/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1196349/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1329493/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1472501/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (12721/8192), false⟩))
private def neg16 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (599199/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (305071/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1258061/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1317893/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350931/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379013/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (206645/131072), true⟩))
private theorem checked16 : OrdinaryEvidence p16 ⟨1, 45⟩ :=
  .rays pos16 neg16 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p18 : TraceProfile := ⟨⟨11, 7, (4247/8192), (4087/16384), (20181/65536), (516589866/10000000000), ⟨(39/32), (5/4)⟩⟩, 0, 6, 4⟩
private def pos18 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(256517/131072), (704065/1048576), (997917/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (16663/16384), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1195285/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1328929/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1472195/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628121/1048576), false⟩))
private def neg18 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1199445/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (152653/131072), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (314711/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (659243/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (702065/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379077/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (25833/16384), true⟩))
private theorem checked18 : OrdinaryEvidence p18 ⟨1, 45⟩ :=
  .rays pos18 neg18 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p22 : TraceProfile := ⟨⟨11, 7, (21977/65536), (1401/4096), (21827/65536), (227371050/10000000000), ⟨(9/8), (37/32)⟩⟩, 0, 6, 4⟩
private def pos22 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(887225/524288), (137903/262144), (959199/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (333073/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (737011/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814561/524288), false⟩))
private def neg22 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1228739/1048576), (83129/524288), (1180835/1048576), true⟩) (.terminal ⟨(1408963/1048576), (77443/262144), (74567/65536), true⟩)) (.terminal ⟨(1460585/1048576), (347503/1048576), (598221/524288), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1215517/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (313525/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1314903/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1401681/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1514767/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652397/1048576), true⟩))
private theorem checked22 : OrdinaryEvidence p22 ⟨1, 45⟩ :=
  .rays pos22 neg22 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p24 : TraceProfile := ⟨⟨11, 7, (21375/65536), (22489/65536), (5601/16384), (-8381325/10000000000), ⟨(35/32), (9/8)⟩⟩, 0, 6, 4⟩
private def pos24 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(871627/524288), (533013/1048576), (479791/524288), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (1203643/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (666701/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (368657/262144), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814727/524288), false⟩))
private def neg24 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1228739/1048576), (83129/524288), (1178527/1048576), true⟩) (.terminal ⟨(1408963/1048576), (77443/262144), (1190903/1048576), true⟩)) (.terminal ⟨(1436547/1048576), (165051/524288), (596365/524288), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1213579/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (626247/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (41053/32768), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350215/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378563/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652091/1048576), true⟩))
private theorem checked24 : OrdinaryEvidence p24 ⟨1, 45⟩ :=
  .rays pos24 neg24 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p26 : TraceProfile := ⟨⟨11, 7, (5419/16384), (11227/32768), (11057/32768), (109181951/10000000000), ⟨(71/64), (73/64)⟩⟩, 0, 6, 4⟩
private def pos26 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(1758605/1048576), (271103/524288), (959331/1048576), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (1474325/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (203661/131072), false⟩))
private def neg26 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1228739/1048576), (83129/524288), (1179685/1048576), true⟩) (.terminal ⟨(1408963/1048576), (77443/262144), (595995/524288), true⟩)) (.terminal ⟨(1448409/1048576), (338725/1048576), (1194585/1048576), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (607275/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1253299/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1314301/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1401271/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (757255/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (413061/262144), true⟩))
private theorem checked26 : OrdinaryEvidence p26 ⟨1, 45⟩ :=
  .rays pos26 neg26 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p28 : TraceProfile := ⟨⟨11, 7, (11139/32768), (11187/32768), (21543/65536), (345559398/10000000000), ⟨(73/64), (75/64)⟩⟩, 0, 6, 4⟩
private def pos28 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(1789167/1048576), (560273/1048576), (119849/131072), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1331735/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1473719/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628955/1048576), false⟩))
private def neg28 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1228739/1048576), (83129/524288), (295495/262144), true⟩) (.terminal ⟨(1408963/1048576), (77443/262144), (298537/262144), true⟩)) (.terminal ⟨(1473037/1048576), (89101/262144), (299575/262144), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (38015/32768), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (627449/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1315505/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1402091/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1515025/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (826275/524288), true⟩))
private theorem checked28 : OrdinaryEvidence p28 ⟨1, 45⟩ :=
  .rays pos28 neg28 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p32 : TraceProfile := ⟨⟨11, 7, (10763/32768), (2809/8192), (11129/32768), (147643424/10000000000), ⟨(35/32), (73/64)⟩⟩, 0, 6, 4⟩
private def pos32 : OrdinaryRays.Certificate := (.terminal ⟨(880037/524288), (271541/524288), (119961/131072), false⟩)
private def neg32 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(704451/524288), (154863/524288), (1190899/1048576), true⟩) (.terminal ⟨(361517/262144), (337029/1048576), (1193357/1048576), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1213579/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (626247/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (41053/32768), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350215/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378563/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652091/1048576), true⟩))
private theorem checked32 : OrdinaryEvidence p32 ⟨1, 45⟩ :=
  .rays pos32 neg32 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p33 : TraceProfile := ⟨⟨11, 7, (34191/65536), (8163/32768), (20049/65536), (513863413/10000000000), ⟨(79/64), (5/4)⟩⟩, 0, 6, 4⟩
private def pos33 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(514393/262144), (706839/1048576), (998959/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1328929/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1472195/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628121/1048576), false⟩))
private def neg33 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1200487/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (76385/65536), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (157453/131072), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1319077/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (175567/131072), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379141/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1653465/1048576), true⟩))
private theorem checked33 : OrdinaryEvidence p33 ⟨1, 45⟩ :=
  .rays pos33 neg33 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p35 : TraceProfile := ⟨⟨11, 7, (969/4096), (11043/32768), (28697/65536), (-2070547264/10000000000), ⟨(25/32), (53/64)⟩⟩, 0, 6, 4⟩
private def pos35 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(183279/131072), (351549/1048576), (967709/1048576), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (1480311/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (816297/524288), false⟩))
private def neg35 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(310587/262144), (11113/65536), (1154893/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (298273/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (617859/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (650621/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1392477/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1509037/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (824507/524288), true⟩))
private theorem checked35 : OrdinaryEvidence p35 ⟨1, 45⟩ :=
  .rays pos35 neg35 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p36 : TraceProfile := ⟨⟨11, 7, (8053/32768), (5563/16384), (14003/32768), (-1847143243/10000000000), ⟨(13/16), (55/64)⟩⟩, 0, 6, 4⟩
private def pos36 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(1492847/1048576), (92603/262144), (120785/131072), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (1479719/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1632265/1048576), false⟩))
private def neg36 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1259423/1048576), (192121/1048576), (1158841/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (597619/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (618729/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (162815/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1393329/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1509563/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1649323/1048576), true⟩))
private theorem checked36 : OrdinaryEvidence p36 ⟨1, 45⟩ :=
  .rays pos36 neg36 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p37 : TraceProfile := ⟨⟨11, 7, (6075/16384), (16583/65536), (3373/8192), (-1688902523/10000000000), ⟨(55/64), (29/32)⟩⟩, 0, 6, 4⟩
private def pos37 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(1669381/1048576), (487609/1048576), (248393/262144), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (152185/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (335255/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (369707/262144), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1631771/1048576), false⟩))
private def neg37 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (1145747/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1198413/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1240041/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1304423/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1394601/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1510351/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (824893/524288), true⟩))
private theorem checked37 : OrdinaryEvidence p37 ⟨1, 45⟩ :=
  .rays pos37 neg37 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p38 : TraceProfile := ⟨⟨11, 7, (3145/8192), (4161/16384), (26315/65536), (-1480522896/10000000000), ⟨(57/64), (15/16)⟩⟩, 0, 6, 4⟩
private def pos38 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(850715/524288), (507549/1048576), (496715/524288), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (151945/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (334987/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184779/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815721/524288), false⟩))
private def neg38 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1176195/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1200503/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1241745/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (652841/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1395445/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (755437/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650095/1048576), true⟩))
private theorem checked38 : OrdinaryEvidence p38 ⟨1, 45⟩ :=
  .rays pos38 neg38 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p39 : TraceProfile := ⟨⟨11, 7, (8505/32768), (22435/65536), (3373/8192), (-1514190608/10000000000), ⟨(55/64), (29/32)⟩⟩, 0, 6, 4⟩
private def pos39 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1533505/1048576), (99647/262144), (482143/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (276955/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (152185/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (335255/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (369707/262144), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1631771/1048576), false⟩))
private def neg39 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1286465/1048576), (107199/524288), (1164725/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1198413/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1240041/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1304423/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1394601/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1510351/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (824893/524288), true⟩))
private theorem checked39 : OrdinaryEvidence p39 ⟨1, 45⟩ :=
  .rays pos39 neg39 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p40 : TraceProfile := ⟨⟨11, 7, (4403/16384), (22519/65536), (26315/65536), (-1293457537/10000000000), ⟨(57/64), (15/16)⟩⟩, 0, 6, 4⟩
private def pos40 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(24397/16384), (52187/131072), (963133/1048576), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (151945/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (334987/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184779/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815721/524288), false⟩))
private def neg40 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(81597/65536), (229841/1048576), (584315/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1200503/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1241745/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (652841/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1395445/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (755437/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650095/1048576), true⟩))
private theorem checked40 : OrdinaryEvidence p40 ⟨1, 45⟩ :=
  .rays pos40 neg40 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p41 : TraceProfile := ⟨⟨11, 7, (13999/65536), (21503/65536), (7613/16384), (-2629567419/10000000000), ⟨(45/64), (3/4)⟩⟩, 0, 6, 4⟩
private def pos41 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1402501/1048576), (38119/131072), (971861/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1123931/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (19169/16384), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1346307/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1481785/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (816707/524288), false⟩))
private def neg41 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1202337/1048576), (143481/1048576), (572439/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (148453/131072), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (615651/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (649007/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1390333/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (376929/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1648239/1048576), true⟩))
private theorem checked41 : OrdinaryEvidence p41 ⟨1, 45⟩ :=
  .rays pos41 neg41 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p42 : TraceProfile := ⟨⟨11, 7, (14601/65536), (2721/8192), (29747/65536), (-2405858854/10000000000), ⟨(47/64), (25/32)⟩⟩, 0, 6, 4⟩
private def pos42 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1427785/1048576), (323687/1048576), (970165/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (560409/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (612491/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1345259/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (370299/262144), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1633087/1048576), false⟩))
private def neg42 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(608895/524288), (19609/131072), (574451/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1189829/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1233079/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1299311/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1391193/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1508245/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1648549/1048576), true⟩))
private theorem checked42 : OrdinaryEvidence p42 ⟨1, 45⟩ :=
  .rays pos42 neg42 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p43 : TraceProfile := ⟨⟨11, 7, (13225/32768), (8349/32768), (25331/65536), (-1170035742/10000000000), ⟨(15/16), (63/64)⟩⟩, 0, 6, 4⟩
private def pos43 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1750333/1048576), (537263/1048576), (248345/262144), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (549603/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (606323/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1338329/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184667/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815473/524288), false⟩))
private def neg43 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1179689/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1203597/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (311069/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (653779/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (698353/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (755829/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650557/1048576), true⟩))
private theorem checked43 : OrdinaryEvidence p43 ⟨1, 45⟩ :=
  .rays pos43 neg43 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p44 : TraceProfile := ⟨⟨11, 7, (13655/32768), (16711/65536), (12345/32768), (-964720941/10000000000), ⟨(31/32), (65/64)⟩⟩, 0, 6, 4⟩
private def pos44 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(445913/262144), (557035/1048576), (993489/1048576), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (151335/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (334311/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1476737/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1630615/1048576), false⟩))
private def neg44 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (36937/32768), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1205633/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (622973/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (10225/8192), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1397543/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1512179/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103179/65536), true⟩))
private theorem checked44 : OrdinaryEvidence p44 ⟨1, 45⟩ :=
  .rays pos44 neg44 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p45 : TraceProfile := ⟨⟨11, 7, (18515/65536), (353/1024), (25331/65536), (-965118047/10000000000), ⟨(15/16), (63/64)⟩⟩, 0, 6, 4⟩
private def pos45 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(802147/524288), (111477/262144), (961635/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (549603/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (606323/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1338329/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184667/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815473/524288), false⟩))
private def neg45 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1335219/1048576), (126701/524288), (1174419/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1203597/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (311069/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (653779/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (698353/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (755829/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650557/1048576), true⟩))
private theorem checked45 : OrdinaryEvidence p45 ⟨1, 45⟩ :=
  .rays pos45 neg45 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p46 : TraceProfile := ⟨⟨11, 7, (19117/65536), (22609/65536), (12345/32768), (-748558072/10000000000), ⟨(31/32), (65/64)⟩⟩, 0, 6, 4⟩
private def pos46 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(204177/131072), (116193/262144), (960757/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (334311/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1476737/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1630615/1048576), false⟩))
private def neg46 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1356053/1048576), (269637/1048576), (294565/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1205633/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (622973/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (10225/8192), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1397543/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1512179/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103179/65536), true⟩))
private theorem checked46 : OrdinaryEvidence p46 ⟨1, 45⟩ :=
  .rays pos46 neg46 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p47 : TraceProfile := ⟨⟨11, 7, (2559/8192), (2821/8192), (91/256), (-326055029/10000000000), ⟨(67/64), (69/64)⟩⟩, 0, 6, 4⟩
private def pos47 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(848417/524288), (504713/1048576), (960245/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1088305/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1206689/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1335057/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (737767/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (6367/4096), false⟩))
private def neg47 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(75/64), (83155/524288), (1175017/1048576), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (37113/32768), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (302659/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1250063/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1311873/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1399621/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378369/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103227/65536), true⟩))
private theorem checked47 : OrdinaryEvidence p47 ⟨1, 45⟩ :=
  .rays pos47 neg47 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p49 : TraceProfile := ⟨⟨11, 7, (20773/65536), (11273/32768), (22995/65536), (-220411014/10000000000), ⟨(17/16), (35/32)⟩⟩, 0, 6, 4⟩
private def pos49 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1712133/1048576), (514125/1048576), (479991/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (543211/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (602839/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1334507/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (46101/32768), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814893/524288), false⟩))
private def neg49 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(75/64), (83155/524288), (1176195/1048576), true⟩) (.terminal ⟨(1413169/1048576), (312897/1048576), (9289/8192), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (605811/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (312719/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (656241/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1400035/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1513735/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1651785/1048576), true⟩))
private theorem checked49 : OrdinaryEvidence p49 ⟨1, 45⟩ :=
  .rays pos49 neg49 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p52 : TraceProfile := ⟨⟨11, 7, (9935/32768), (22599/65536), (23907/65536), (-538949997/10000000000), ⟨(65/64), (67/64)⟩⟩, 0, 6, 4⟩
private def pos52 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(52091/32768), (486057/1048576), (960933/1048576), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (604347/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1336153/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184517/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (407571/262144), false⟩))
private def neg52 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(75/64), (83155/524288), (586319/524288), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (592693/524288), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (604325/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (624213/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1310649/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (174849/131072), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (756479/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1651325/1048576), true⟩))
private theorem checked52 : OrdinaryEvidence p52 ⟨1, 45⟩ :=
  .rays pos52 neg52 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p54 : TraceProfile := ⟨⟨11, 7, (20171/65536), (11293/32768), (1475/4096), (-432248184/10000000000), ⟨(33/32), (17/16)⟩⟩, 0, 6, 4⟩
private def pos54 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1681911/1048576), (247725/524288), (960599/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1090167/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (603847/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1335605/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1475835/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815059/524288), false⟩))
private def neg54 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(75/64), (83155/524288), (1173831/1048576), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (148313/131072), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1209645/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (624623/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (655631/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1399207/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1513217/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (825739/524288), true⟩))
private theorem checked54 : OrdinaryEvidence p54 ⟨1, 45⟩ :=
  .rays pos54 neg54 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p56 : TraceProfile := ⟨⟨11, 7, (18967/65536), (22607/65536), (24849/65536), (-862330918/10000000000), ⟨(31/32), 1⟩⟩, 0, 6, 4⟩
private def pos56 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(50705/32768), (114445/262144), (962087/1048576), false⟩) (.terminal ⟨(442429/262144), (548811/1048576), (248493/262144), false⟩)) (.terminal ⟨(311357/131072), (453611/524288), (548717/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1211665/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1337787/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1477037/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1630781/1048576), false⟩))
private def neg56 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1347263/1048576), (131409/524288), (1177635/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1205633/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (622973/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (10225/8192), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1397543/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1512179/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103179/65536), true⟩))
private theorem checked56 : OrdinaryEvidence p56 ⟨1, 45⟩ :=
  .rays pos56 neg56 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p58 : TraceProfile := ⟨⟨11, 7, (4817/16384), (11305/32768), (6133/16384), (-754049327/10000000000), ⟨(63/64), (65/64)⟩⟩, 0, 6, 4⟩
private def pos58 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(1637135/1048576), (467157/1048576), (961653/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (334311/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1476737/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1630615/1048576), false⟩))
private def neg58 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1357937/1048576), (271093/1048576), (36861/32768), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (301661/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (155847/131072), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (654709/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (174745/131072), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1512439/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (825509/524288), true⟩))
private theorem checked58 : OrdinaryEvidence p58 ⟨1, 45⟩ :=
  .rays pos58 neg58 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p65 : TraceProfile := ⟨⟨11, 7, (4591/16384), (2823/8192), (25493/65536), (-1080385466/10000000000), ⟨(15/16), (31/32)⟩⟩, 0, 6, 4⟩
private def pos65 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(1593531/1048576), (219425/524288), (962979/1048576), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (1477635/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1631111/1048576), false⟩))
private def neg65 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1326831/1048576), (123397/524288), (1173811/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1203597/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (311069/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (653779/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (698353/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (755829/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650557/1048576), true⟩))
private theorem checked65 : OrdinaryEvidence p65 ⟨1, 45⟩ :=
  .rays pos65 neg65 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p67 : TraceProfile := ⟨⟨11, 7, (18665/65536), (22599/65536), (12585/32768), (-971133851/10000000000), ⟨(61/64), (63/64)⟩⟩, 0, 6, 4⟩
private def pos67 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(804041/524288), (448381/1048576), (481271/524288), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (606323/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1338329/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184667/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815473/524288), false⟩))
private def neg67 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1336983/1048576), (127393/524288), (73483/65536), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (602309/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (155639/131072), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (327045/262144), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1397125/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1511919/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650711/1048576), true⟩))
private theorem checked67 : OrdinaryEvidence p67 ⟨1, 45⟩ :=
  .rays pos67 neg67 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p72 : TraceProfile := ⟨⟨11, 7, (22429/65536), (1397/4096), (21403/65536), (309062827/10000000000), ⟨(37/32), (75/64)⟩⟩, 0, 6, 4⟩
private def pos72 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(1793893/1048576), (563039/1048576), (959943/1048576), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (1473719/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628955/1048576), false⟩))
private def neg72 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1228739/1048576), (83129/524288), (1183117/1048576), true⟩) (.terminal ⟨(1408963/1048576), (77443/262144), (597609/524288), true⟩)) (.split (.terminal ⟨(1475639/1048576), (358255/1048576), (599757/524288), true⟩) (.terminal ⟨(1589309/1048576), (109017/262144), (150829/131072), true⟩))) (.terminal ⟨(442429/262144), (548811/1048576), (1217437/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1255693/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (164513/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350625/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (757641/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (826351/524288), true⟩))
private theorem checked72 : OrdinaryEvidence p72 ⟨1, 45⟩ :=
  .rays pos72 neg72 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p74 : TraceProfile := ⟨⟨11, 7, (33761/65536), (16369/65536), (20313/65536), (417975079/10000000000), ⟨(39/32), (79/64)⟩⟩, 0, 6, 4⟩
private def pos74 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(2039283/1048576), (697477/1048576), (998595/1048576), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (1472501/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (12721/8192), false⟩))
private def neg74 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1199445/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (152653/131072), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (314711/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (659243/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (702065/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379077/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (25833/16384), true⟩))
private theorem checked74 : OrdinaryEvidence p74 ⟨1, 45⟩ :=
  .rays pos74 neg74 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p76 : TraceProfile := ⟨⟨11, 7, (32901/65536), (16449/65536), (20851/65536), (224870405/10000000000), ⟨(19/16), (77/64)⟩⟩, 0, 6, 4⟩
private def pos76 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(2002759/1048576), (339263/524288), (498937/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1072667/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (299615/262144), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1330617/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (736555/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814311/524288), false⟩))
private def neg76 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1197345/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1219339/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1257275/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658649/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1403317/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378949/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103313/65536), true⟩))
private theorem checked76 : OrdinaryEvidence p76 ⟨1, 45⟩ :=
  .rays pos76 neg76 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p78 : TraceProfile := ⟨⟨11, 7, (11365/32768), (22305/65536), (21125/65536), (427120161/10000000000), ⟨(75/64), (19/16)⟩⟩, 0, 6, 4⟩
private def pos78 : OrdinaryRays.Certificate := (.terminal ⟨(1811291/1048576), (573159/1048576), (960189/1048576), false⟩)
private def neg78 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1228739/1048576), (83129/524288), (148031/131072), true⟩) (.terminal ⟨(1408963/1048576), (77443/262144), (598141/524288), true⟩)) (.split (.terminal ⟨(1488191/1048576), (367137/1048576), (600675/524288), true⟩) (.terminal ⟨(1589309/1048576), (109017/262144), (603819/524288), true⟩))) (.terminal ⟨(442429/262144), (548811/1048576), (1218391/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1256485/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658351/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1402909/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1515539/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652855/1048576), true⟩))
private theorem checked78 : OrdinaryEvidence p78 ⟨1, 45⟩ :=
  .rays pos78 neg78 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p80 : TraceProfile := ⟨⟨11, 7, (23031/65536), (22255/65536), (20851/65536), (544715063/10000000000), ⟨(19/16), (77/64)⟩⟩, 0, 6, 4⟩
private def pos80 : OrdinaryRays.Certificate := (.terminal ⟨(457213/262144), (583277/1048576), (480237/524288), false⟩)
private def neg80 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1228739/1048576), (83129/524288), (1185373/1048576), true⟩) (.terminal ⟨(1408963/1048576), (77443/262144), (1197341/1048576), true⟩)) (.split (.terminal ⟨(1500919/1048576), (376067/1048576), (1203181/1048576), true⟩) (.terminal ⟨(1589309/1048576), (109017/262144), (604319/524288), true⟩))) (.terminal ⟨(442429/262144), (548811/1048576), (1219339/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1257275/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658649/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1403317/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378949/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103313/65536), true⟩))
private theorem checked80 : OrdinaryEvidence p80 ⟨1, 45⟩ :=
  .rays pos80 neg80 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p81 : TraceProfile := ⟨⟨11, 7, (10763/32768), (2809/8192), (11129/32768), (-14673533/10000000000), ⟨(71/64), (9/8)⟩⟩, 0, 6, 4⟩
private def pos81 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(1746907/1048576), (66901/131072), (240117/262144), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (1203643/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (666701/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (368657/262144), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814727/524288), false⟩))
private def neg81 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1228739/1048576), (83129/524288), (1179685/1048576), true⟩) (.terminal ⟨(1408963/1048576), (77443/262144), (595995/524288), true⟩)) (.split (.terminal ⟨(359747/262144), (165941/524288), (74623/65536), true⟩) (.terminal ⟨(1589309/1048576), (109017/262144), (1203585/1048576), true⟩))) (.terminal ⟨(442429/262144), (548811/1048576), (607275/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1253299/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1314301/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1401271/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (757255/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (413061/262144), true⟩))
private theorem checked81 : OrdinaryEvidence p81 ⟨1, 45⟩ :=
  .rays pos81 neg81 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p83 : TraceProfile := ⟨⟨11, 7, (1383/4096), (22395/65536), (21685/65536), (192884638/10000000000), ⟨(73/64), (37/32)⟩⟩, 0, 6, 4⟩
private def pos83 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(442307/262144), (548521/1048576), (957921/1048576), false⟩) (.terminal ⟨(1778033/1048576), (553727/1048576), (960071/1048576), false⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1078691/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (600793/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (333073/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (737011/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814561/524288), false⟩))
private def neg83 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1228739/1048576), (83129/524288), (295495/262144), true⟩) (.terminal ⟨(1408963/1048576), (77443/262144), (298537/262144), true⟩)) (.split (.terminal ⟨(731607/524288), (87347/262144), (1197669/1048576), true⟩) (.terminal ⟨(1589309/1048576), (109017/262144), (602811/524288), true⟩))) (.terminal ⟨(442429/262144), (548811/1048576), (38015/32768), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (627449/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1315505/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1402091/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1515025/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (826275/524288), true⟩))
private theorem checked83 : OrdinaryEvidence p83 ⟨1, 45⟩ :=
  .rays pos83 neg83 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p86 : TraceProfile := ⟨⟨11, 7, (2653/8192), (22505/65536), (11275/32768), (-119275072/10000000000), ⟨(35/32), (71/64)⟩⟩, 0, 6, 4⟩
private def pos86 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1731561/1048576), (131489/262144), (960719/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (135565/131072), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1204663/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1333955/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (737465/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (407405/262144), false⟩))
private def neg86 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1228739/1048576), (83129/524288), (1178527/1048576), true⟩) (.terminal ⟨(1408963/1048576), (77443/262144), (1190903/1048576), true⟩)) (.terminal ⟨(97/64), (109007/262144), (1202555/1048576), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1213579/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (626247/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (41053/32768), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350215/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378563/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652091/1048576), true⟩))
private theorem checked86 : OrdinaryEvidence p86 ⟨1, 45⟩ :=
  .rays pos86 neg86 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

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
  | 10 => some ⟨p10, checked10⟩
  | 12 => some ⟨p12, checked12⟩
  | 14 => some ⟨p14, checked14⟩
  | 16 => some ⟨p16, checked16⟩
  | 18 => some ⟨p18, checked18⟩
  | 22 => some ⟨p22, checked22⟩
  | 24 => some ⟨p24, checked24⟩
  | 26 => some ⟨p26, checked26⟩
  | 28 => some ⟨p28, checked28⟩
  | 32 => some ⟨p32, checked32⟩
  | 33 => some ⟨p33, checked33⟩
  | 35 => some ⟨p35, checked35⟩
  | 36 => some ⟨p36, checked36⟩
  | 37 => some ⟨p37, checked37⟩
  | 38 => some ⟨p38, checked38⟩
  | 39 => some ⟨p39, checked39⟩
  | 40 => some ⟨p40, checked40⟩
  | 41 => some ⟨p41, checked41⟩
  | 42 => some ⟨p42, checked42⟩
  | 43 => some ⟨p43, checked43⟩
  | 44 => some ⟨p44, checked44⟩
  | 45 => some ⟨p45, checked45⟩
  | 46 => some ⟨p46, checked46⟩
  | 47 => some ⟨p47, checked47⟩
  | 49 => some ⟨p49, checked49⟩
  | 52 => some ⟨p52, checked52⟩
  | 54 => some ⟨p54, checked54⟩
  | 56 => some ⟨p56, checked56⟩
  | 58 => some ⟨p58, checked58⟩
  | 65 => some ⟨p65, checked65⟩
  | 67 => some ⟨p67, checked67⟩
  | 72 => some ⟨p72, checked72⟩
  | 74 => some ⟨p74, checked74⟩
  | 76 => some ⟨p76, checked76⟩
  | 78 => some ⟨p78, checked78⟩
  | 80 => some ⟨p80, checked80⟩
  | 81 => some ⟨p81, checked81⟩
  | 83 => some ⟨p83, checked83⟩
  | 86 => some ⟨p86, checked86⟩
  | _ => none

end Borcea.LowDegreeCover.Degree6Ordinary
