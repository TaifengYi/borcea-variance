import Borcea.OrdinaryRowData

namespace Borcea.LowDegreeCover.Degree5Local

open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def p70 : TraceProfile := ⟨⟨11, 7, (147/512), (5651/16384), (25009/65536), (-977082391/10000000000), ⟨(31/32), (63/64)⟩⟩, 0, 5, 3⟩
private def pos70 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(1611649/1048576), (28169/65536), (15053/16384), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (606323/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1338329/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184667/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815473/524288), false⟩))
private def neg70 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1338647/1048576), (128045/524288), (1177021/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1205633/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (622973/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (10225/8192), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1397543/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1512179/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103179/65536), true⟩))
private theorem checked70 : OrdinaryEvidence p70 ⟨1, 45⟩ :=
  .rays pos70 neg70 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p71 : TraceProfile := ⟨⟨11, 7, (9709/32768), (22609/65536), (24375/65536), (-759335137/10000000000), ⟨1, (65/64)⟩⟩, 0, 5, 3⟩
private def pos71 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(820549/524288), (117423/262144), (481301/524288), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (1476737/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1630615/1048576), false⟩))
private def neg71 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1359593/1048576), (272371/1048576), (295205/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1207649/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (623801/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (655017/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (174797/131072), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1512699/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (412793/262144), true⟩))
private theorem checked71 : OrdinaryEvidence p71 ⟨1, 45⟩ :=
  .rays pos71 neg71 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p73 : TraceProfile := ⟨⟨11, 7, (6263/8192), (14105/65536), (14699/65536), (3545239300/10000000000), ⟨(115/64), (59/32)⟩⟩, 0, 5, 3⟩
private def pos73 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(2686175/1048576), (246595/262144), (125013/131072), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1306347/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1460299/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1621699/1048576), false⟩))
private def neg73 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (607275/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1253287/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (642977/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1339377/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1418689/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (762803/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (414723/262144), true⟩))
private theorem checked73 : OrdinaryEvidence p73 ⟨1, 45⟩ :=
  .rays pos73 neg73 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p74 : TraceProfile := ⟨⟨11, 7, (12741/16384), (13975/65536), (897/4096), (3697559446/10000000000), ⟨(117/64), (15/8)⟩⟩, 0, 5, 3⟩
private def pos74 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (474797/524288), false⟩) (.terminal ⟨(2726481/1048576), (1001997/1048576), (125191/131072), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (573589/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1305091/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (182457/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (405339/262144), false⟩))
private def neg74 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (38015/32768), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (627443/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (643663/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1340453/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1419451/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1526099/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (829595/524288), true⟩))
private theorem checked74 : OrdinaryEvidence p74 ⟨1, 45⟩ :=
  .rays pos74 neg74 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p75 : TraceProfile := ⟨⟨11, 7, (52255/65536), (6891/32768), (13851/65536), (3922587930/10000000000), ⟨(15/8), (123/64)⟩⟩, 0, 5, 3⟩
private def pos75 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (7315/8192), false⟩) (.split (.terminal ⟨(696799/262144), (256273/262144), (501845/524288), false⟩) (.terminal ⟨(802877/262144), (73355/65536), (1068503/1048576), false⟩))) (.terminal ⟨(245821/65536), (693111/524288), (1143039/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (651597/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1458689/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (810421/524288), false⟩))
private def neg75 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (1219339/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1257263/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1289367/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (167757/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (710295/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1526837/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1659637/1048576), true⟩))
private theorem checked75 : OrdinaryEvidence p75 ⟨1, 45⟩ :=
  .rays pos75 neg75 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p76 : TraceProfile := ⟨⟨11, 7, (53115/65536), (6827/32768), (13529/65536), (4070294567/10000000000), ⟨(61/32), (125/64)⟩⟩, 0, 5, 3⟩
private def pos76 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(353487/131072), (1040293/1048576), (1005157/1048576), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (729021/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1620499/1048576), false⟩))
private def neg76 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (152653/131072), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (78677/65536), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1290717/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (671559/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (710673/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (47729/32768), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1659935/1048576), true⟩))
private theorem checked76 : OrdinaryEvidence p76 ⟨1, 45⟩ :=
  .rays pos76 neg76 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p77 : TraceProfile := ⟨⟨11, 7, (54405/65536), (1683/8192), (13065/65536), (4288522689/10000000000), ⟨(125/64), 2⟩⟩, 0, 5, 3⟩
private def pos77 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (911319/1048576), false⟩) (.terminal ⟨(2889145/1048576), (1062761/1048576), (1007369/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1135933/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1299995/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1457069/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1619983/1048576), false⟩))
private def neg77 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1243411/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1261165/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (646363/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (672351/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1422475/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (764031/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1660381/1048576), true⟩))
private theorem checked77 : OrdinaryEvidence p77 ⟨1, 45⟩ :=
  .rays pos77 neg77 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p78 : TraceProfile := ⟨⟨11, 7, (55265/65536), (6669/32768), (12767/65536), (4431925963/10000000000), ⟨(127/64), (65/32)⟩⟩, 0, 5, 3⟩
private def pos78 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (450023/524288), false⟩) (.terminal ⟨(2930155/1048576), (1077541/1048576), (252215/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (566507/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (649351/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (728209/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (809819/524288), false⟩))
private def neg78 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1245087/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (631353/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1294055/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (168219/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1423225/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (764275/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (830339/524288), true⟩))
private theorem checked78 : OrdinaryEvidence p78 ⟨1, 45⟩ :=
  .rays pos78 neg78 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p79 : TraceProfile := ⟨⟨11, 7, (29353/32768), (12847/65536), (5831/32768), (4988245216/10000000000), ⟨(135/64), (69/32)⟩⟩, 0, 5, 3⟩
private def pos79 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (421837/524288), false⟩) (.terminal ⟨(1547893/524288), (567599/524288), (253743/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1120865/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1293451/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (363449/262144), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (101141/65536), false⟩))
private def neg79 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1251663/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (634379/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (324823/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (84369/65536), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1426201/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (765247/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (830931/524288), true⟩))
private theorem checked79 : OrdinaryEvidence p79 ⟨1, 45⟩ :=
  .rays pos79 neg79 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p80 : TraceProfile := ⟨⟨11, 7, (29783/32768), (12727/65536), (11405/65536), (5123328743/10000000000), ⟨(137/64), (35/16)⟩⟩, 0, 5, 3⟩
private def pos80 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (103157/131072), false⟩) (.terminal ⟨(3137559/1048576), (287313/262144), (1016529/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (279425/262144), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (646059/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (90821/65536), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1617909/1048576), false⟩))
private def neg80 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(524349/524288), (61/524288), (617411/524288), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (1253281/1048576), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1270245/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1300581/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (675465/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1426939/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (765489/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1662157/1048576), true⟩))
private theorem checked80 : OrdinaryEvidence p80 ⟨1, 45⟩ :=
  .rays pos80 neg80 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p81 : TraceProfile := ⟨⟨11, 7, (14139/16384), (411/2048), (12337/65536), (4643501674/10000000000), ⟨(65/32), (133/64)⟩⟩, 0, 5, 3⟩
private def pos81 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (881365/1048576), false⟩) (.split (.terminal ⟨(93497/32768), (68713/65536), (505557/524288), false⟩) (.terminal ⟨(802877/262144), (73355/65536), (1046255/1048576), false⟩))) (.terminal ⟨(245821/65536), (693111/524288), (564275/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (324187/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (727719/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1619121/1048576), false⟩))
private def neg81 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (623789/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (316249/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (648017/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (673659/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1424345/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1529281/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (830561/524288), true⟩))
private theorem checked81 : OrdinaryEvidence p81 ⟨1, 45⟩ :=
  .rays pos81 neg81 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p82 : TraceProfile := ⟨⟨11, 7, (7177/8192), (13029/65536), (12061/65536), (4782653264/10000000000), ⟨(33/16), (135/64)⟩⟩, 0, 5, 3⟩
private def pos82 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3033225/1048576), (1113791/1048576), (1012627/1048576), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (1125513/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1295435/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1454783/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1618775/1048576), false⟩))
private def neg82 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1249221/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1266509/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1297343/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (337089/262144), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1425089/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1529767/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (830709/524288), true⟩))
private theorem checked82 : OrdinaryEvidence p82 ⟨1, 45⟩ :=
  .rays pos82 neg82 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p83 : TraceProfile := ⟨⟨11, 7, (8763/16384), (16235/65536), (4883/16384), (802892888/10000000000), ⟨(5/4), (83/64)⟩⟩, 0, 5, 3⟩
private def pos83 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(1050895/524288), (364567/524288), (499007/524288), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (1471277/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (406905/262144), false⟩))
private def neg83 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (300381/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1223091/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (630201/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1319667/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (351235/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1516819/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1653617/1048576), true⟩))
private theorem checked83 : OrdinaryEvidence p83 ⟨1, 45⟩ :=
  .rays pos83 neg83 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p84 : TraceProfile := ⟨⟨11, 7, (4489/8192), (8069/32768), (9515/32768), (988956046/10000000000), ⟨(41/32), (85/64)⟩⟩, 0, 5, 3⟩
private def pos84 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(2138867/1048576), (747471/1048576), (124855/131072), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (131941/131072), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (594939/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1326087/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1470663/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1627285/1048576), false⟩))
private def neg84 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (601791/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1224941/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (315487/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (660421/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (351437/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (758665/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1653921/1048576), true⟩))
private theorem checked84 : OrdinaryEvidence p84 ⟨1, 45⟩ :=
  .rays pos84 neg84 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p85 : TraceProfile := ⟨⟨11, 7, (21763/32768), (15981/65536), (21413/65536), (532162726/10000000000), ⟨(85/64), (11/8)⟩⟩, 0, 5, 3⟩
private def pos85 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(442307/262144), (548521/1048576), (55497/65536), false⟩) (.terminal ⟨(2138101/1048576), (747095/1048576), (989009/1048576), false⟩)) (.terminal ⟨(311357/131072), (453611/524288), (524323/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (593281/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (331091/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (734869/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (813391/524288), false⟩))
private def neg85 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (591569/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (613843/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (632123/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (41331/32768), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (703477/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (759047/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1654377/1048576), true⟩))
private theorem checked85 : OrdinaryEvidence p85 ⟨1, 45⟩ :=
  .rays pos85 neg85 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p86 : TraceProfile := ⟨⟨11, 7, (44533/65536), (15871/65536), (10433/32768), (714438659/10000000000), ⟨(87/64), (45/32)⟩⟩, 0, 5, 3⟩
private def pos86 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(2175907/1048576), (382737/524288), (247507/262144), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (18505/16384), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1323207/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (22955/16384), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (813223/524288), false⟩))
private def neg86 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (592697/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1229495/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1265765/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (165469/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1407755/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1518601/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (206835/131072), true⟩))
private theorem checked86 : OrdinaryEvidence p86 ⟨1, 45⟩ :=
  .rays pos86 neg86 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p87 : TraceProfile := ⟨⟨11, 7, (18601/32768), (15981/65536), (9151/32768), (1264596088/10000000000), ⟨(85/64), (11/8)⟩⟩, 0, 5, 3⟩
private def pos87 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(34301/16384), (774761/1048576), (1000219/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (524323/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (593281/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (331091/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (734869/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (813391/524288), false⟩))
private def neg87 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(524349/524288), (61/524288), (591565/524288), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (301659/262144), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (613843/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (632123/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (41331/32768), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (703477/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (759047/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1654377/1048576), true⟩))
private theorem checked87 : OrdinaryEvidence p87 ⟨1, 45⟩ :=
  .rays pos87 neg87 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p88 : TraceProfile := ⟨⟨11, 7, (24279/32768), (15395/65536), (18829/65536), (1421437399/10000000000), ⟨(95/64), (49/32)⟩⟩, 0, 5, 3⟩
private def pos88 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(36397/16384), (418477/524288), (497245/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1023513/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1175087/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1318521/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (183329/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (812549/524288), false⟩))
private def neg88 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(524349/524288), (61/524288), (74635/65536), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (152059/131072), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1236577/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (317933/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (664165/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (352733/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1520623/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (827945/524288), true⟩))
private theorem checked88 : OrdinaryEvidence p88 ⟨1, 45⟩ :=
  .rays pos88 neg88 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p89 : TraceProfile := ⟨⟨11, 7, (49565/65536), (7635/32768), (18357/65536), (1596330244/10000000000), ⟨(97/64), (25/16)⟩⟩, 0, 5, 3⟩
private def pos89 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(592275/262144), (854671/1048576), (248961/262144), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1317333/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (733003/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (203095/131072), false⟩))
private def neg89 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(524349/524288), (61/524288), (598147/524288), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (76149/65536), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (619155/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (636599/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (332365/262144), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1411719/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1521125/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (12939/8192), true⟩))
private theorem checked89 : OrdinaryEvidence p89 ⟨1, 45⟩ :=
  .rays pos89 neg89 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p90 : TraceProfile := ⟨⟨11, 7, (23021/32768), (7849/32768), (20073/65536), (983737670/10000000000), ⟨(45/32), (93/64)⟩⟩, 0, 5, 3⟩
private def pos90 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(442307/262144), (548521/1048576), (852169/1048576), false⟩) (.terminal ⟨(2233121/1048576), (792689/1048576), (495823/524288), false⟩)) (.terminal ⟨(311357/131072), (453611/524288), (129567/131072), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (295227/262144), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (660731/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (734095/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1625941/1048576), false⟩))
private def neg90 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (594365/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1232179/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (634011/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (165685/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1408951/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1519361/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (827567/524288), true⟩))
private theorem checked90 : OrdinaryEvidence p90 ⟨1, 45⟩ :=
  .rays pos90 neg90 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p91 : TraceProfile := ⟨⟨11, 7, (47049/65536), (15579/65536), (4891/16384), (1160339886/10000000000), ⟨(23/16), (95/64)⟩⟩, 0, 5, 3⟩
private def pos91 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(2271537/1048576), (810575/1048576), (496385/524288), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (147325/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (660145/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (91723/65536), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (406401/262144), false⟩))
private def neg91 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (1190923/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (616975/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (634757/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (41457/32768), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1409745/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1519867/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1655437/1048576), true⟩))
private theorem checked91 : OrdinaryEvidence p91 ⟨1, 45⟩ :=
  .rays pos91 neg91 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p92 : TraceProfile := ⟨⟨11, 7, (19031/32768), (15871/65536), (8917/32768), (1445404249/10000000000), ⟨(87/64), (45/32)⟩⟩, 0, 5, 3⟩
private def pos92 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(1116645/524288), (792769/1048576), (1001213/1048576), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (18505/16384), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1323207/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (22955/16384), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (813223/524288), false⟩))
private def neg92 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(524349/524288), (61/524288), (592693/524288), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (604321/524288), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1229495/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1265765/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (165469/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1407755/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1518601/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (206835/131072), true⟩))
private theorem checked92 : OrdinaryEvidence p92 ⟨1, 45⟩ :=
  .rays pos92 neg92 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p93 : TraceProfile := ⟨⟨11, 7, (35697/65536), (8081/32768), (9577/32768), (894004567/10000000000), ⟨(41/32), (21/16)⟩⟩, 0, 5, 3⟩
private def pos93 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(531467/262144), (741079/1048576), (499743/524288), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (297743/262144), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (663329/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (735485/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (406863/262144), false⟩))
private def neg93 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (601791/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1224941/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (315487/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (660421/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (351437/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (758665/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1653921/1048576), true⟩))
private theorem checked93 : OrdinaryEvidence p93 ⟨1, 45⟩ :=
  .rays pos93 neg93 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p94 : TraceProfile := ⟨⟨11, 7, (26853/32768), (6175/16384), (21001/65536), (-1171629300/10000000000), ⟨(165/128), (21/16)⟩⟩, 0, 5, 3⟩
private def cover94 : RadialCover := (.split (.split (.guarded ⟨(13303/32768), (25003889/16777216), ⟨(165/128), 1, (24450611/16777216)⟩, ⟨(165/64), (2194995/2097152), (11477197/16777216)⟩⟩ (.ends ⟨(15246805/8388608), (5012155/8388608), (9092415/8388608), (5484927/16777216), (7244951/8388608)⟩ ⟨(32093795/16777216), (5441195/8388608), (1949767/2097152), (-8388607/8388608), 0⟩)) (.empty ⟨1, (25003889/16777216), ⟨(21/16), 12, (173566237/4194304)⟩, ⟨(21/8), 12, (100540573/16777216)⟩⟩)) (.empty ⟨1, (25003889/16777216), ⟨(21/16), 23, (2110948651/16777216)⟩, ⟨(21/8), 23, (340495457/16777216)⟩⟩))
private theorem checked94 : OrdinaryEvidence p94 ⟨1, 45⟩ :=
  .angular cover94 (by decide +kernel)

private def p96 : TraceProfile := ⟨⟨11, 7, (36127/65536), (1007/4096), (9453/32768), (987040146/10000000000), ⟨(83/64), (85/64)⟩⟩, 0, 5, 3⟩
private def pos96 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(536155/262144), (750287/1048576), (1953/2048), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (594939/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1326087/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1470663/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1627285/1048576), false⟩))
private def neg96 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(524349/524288), (61/524288), (73803/65536), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (602305/524288), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (306465/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1262717/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1321427/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1406151/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1517585/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1654073/1048576), true⟩))
private theorem checked96 : OrdinaryEvidence p96 ⟨1, 45⟩ :=
  .rays pos96 neg96 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p97 : TraceProfile := ⟨⟨11, 7, (54351/65536), (24623/65536), (20729/65536), (-1081783919/10000000000), ⟨(167/128), (85/64)⟩⟩, 0, 5, 3⟩
private def cover97 : RadialCover := (.split (.split (.split (.guarded ⟨(56483/131072), (3185225/2097152), ⟨(167/128), 1, (6001517/4194304)⟩, ⟨(167/64), (9432661/8388608), (2866531/4194304)⟩⟩ (.ends ⟨(15280837/8388608), (2515429/4194304), (4536383/4194304), (5263529/16777216), (7187569/8388608)⟩ ⟨(16133713/8388608), (685807/1048576), (15578483/16777216), (-8388607/8388608), 0⟩)) (.empty ⟨1, (3185225/2097152), ⟨(85/64), (13/2), (55476211/4194304)⟩, ⟨(85/32), (13/2), (24766169/16777216)⟩⟩)) (.empty ⟨1, (3185225/2097152), ⟨(85/64), 12, (692670603/16777216)⟩, ⟨(85/32), 12, (50007217/8388608)⟩⟩)) (.empty ⟨1, (3185225/2097152), ⟨(85/64), 23, (1054279613/8388608)⟩, ⟨(85/32), 23, (169837583/8388608)⟩⟩))
private theorem checked97 : OrdinaryEvidence p97 ⟨1, 45⟩ :=
  .angular cover97 (by decide +kernel)

private def p99 : TraceProfile := ⟨⟨11, 7, (36987/65536), (2001/8192), (18421/65536), (1171334972/10000000000), ⟨(85/64), (87/64)⟩⟩, 0, 5, 3⟩
private def pos99 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(1091065/524288), (768469/1048576), (500417/524288), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (331235/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1470047/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (813475/524288), false⟩))
private def neg99 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(524349/524288), (61/524288), (591565/524288), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (301659/262144), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (613843/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (632123/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (41331/32768), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (703477/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (759047/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1654377/1048576), true⟩))
private theorem checked99 : OrdinaryEvidence p99 ⟨1, 45⟩ :=
  .rays pos99 neg99 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p100 : TraceProfile := ⟨⟨11, 7, (55319/65536), (24503/65536), (20329/65536), (-947993089/10000000000), ⟨(85/64), (173/128)⟩⟩, 0, 5, 3⟩
private def cover100 : RadialCover := (.split (.split (.guarded ⟨(30541/65536), (26204815/16777216), ⟨(85/64), 1, (23385861/16777216)⟩, ⟨(85/32), (2595985/2097152), (11431883/16777216)⟩⟩ (.ends ⟨(31264069/16777216), (2610735/4194304), (4531459/4194304), (2358951/8388608), (1780631/2097152)⟩ ⟨(32893887/16777216), (5647757/8388608), (15629955/16777216), (-8388607/8388608), 0⟩)) (.empty ⟨1, (26204815/16777216), ⟨(173/128), 12, (345140793/8388608)⟩, ⟨(173/64), 12, (99227109/16777216)⟩⟩)) (.empty ⟨1, (26204815/16777216), ⟨(173/128), 23, (1052488467/8388608)⟩, ⟨(173/64), 23, (338446079/16777216)⟩⟩))
private theorem checked100 : OrdinaryEvidence p100 ⟨1, 45⟩ :=
  .angular cover100 (by decide +kernel)

private def p102 : TraceProfile := ⟨⟨11, 7, (37417/65536), (7977/32768), (2273/8192), (1262603806/10000000000), ⟨(43/32), (11/8)⟩⟩, 0, 5, 3⟩
private def pos102 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(2201073/1048576), (194383/262144), (1001317/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (524323/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (593281/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (331091/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (734869/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (813391/524288), false⟩))
private def neg102 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(524349/524288), (61/524288), (1184261/1048576), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (603821/524288), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (76787/65536), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1265007/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1323173/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1407355/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379587/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (6463/4096), true⟩))
private theorem checked102 : OrdinaryEvidence p102 ⟨1, 45⟩ :=
  .rays pos102 neg102 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p103 : TraceProfile := ⟨⟨11, 7, (13991/16384), (24421/65536), (20067/65536), (-859441439/10000000000), ⟨(43/32), (175/128)⟩⟩, 0, 5, 3⟩
private def cover103 : RadialCover := (.split (.split (.split (.guarded ⟨(63963/131072), (26690899/16777216), ⟨(43/32), 1, (23001055/16777216)⟩, ⟨(43/16), (2750409/2097152), (5699079/8388608)⟩⟩ (.ends ⟨(989547/524288), (10656991/16777216), (18108697/16777216), (4385429/16777216), (14134765/16777216)⟩ ⟨(8253915/4194304), (2839377/4194304), (3899775/4194304), (-8388607/8388608), 0⟩)) (.empty ⟨1, (26690899/16777216), ⟨(175/128), (13/2), (219276791/16777216)⟩, ⟨(175/64), (13/2), (23979755/16777216)⟩⟩)) (.empty ⟨1, (26690899/16777216), ⟨(175/128), 12, (43043161/1048576)⟩, ⟨(175/64), 12, (24675871/4194304)⟩⟩)) (.empty ⟨1, (26690899/16777216), ⟨(175/128), 23, (1051294985/8388608)⟩, ⟨(175/64), 23, (337627589/16777216)⟩⟩))
private theorem checked103 : OrdinaryEvidence p103 ⟨1, 45⟩ :=
  .angular cover103 (by decide +kernel)

private def p105 : TraceProfile := ⟨⟨11, 7, (37847/65536), (15899/65536), (8975/32768), (1353317151/10000000000), ⟨(87/64), (89/64)⟩⟩, 0, 5, 3⟩
private def pos105 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(2220039/1048576), (786529/1048576), (1001803/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (661893/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (734715/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (813307/524288), false⟩))
private def neg105 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(524349/524288), (61/524288), (592693/524288), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (604321/524288), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1229495/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1265765/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (165469/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1407755/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1518601/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (206835/131072), true⟩))
private theorem checked105 : OrdinaryEvidence p105 ⟨1, 45⟩ :=
  .rays pos105 neg105 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p106 : TraceProfile := ⟨⟨11, 7, (14233/16384), (12147/32768), (19681/65536), (-727554923/10000000000), ⟨(175/128), (89/64)⟩⟩, 0, 5, 3⟩
private def cover106 : RadialCover := (.split (.split (.split (.guarded ⟨(68037/131072), (27426097/16777216), ⟨(175/128), 1, (11231589/8388608)⟩, ⟨(175/64), (11906475/8388608), (5666165/8388608)⟩⟩ (.ends ⟨(32148893/16777216), (170487/262144), (18075579/16777216), (3942327/16777216), (13938385/16777216)⟩ ⟨(16655995/8388608), (11507419/16777216), (3894397/4194304), (-8388607/8388608), 0⟩)) (.empty ⟨1, (27426097/16777216), ⟨(89/64), (13/2), (108852715/8388608)⟩, ⟨(89/32), (13/2), (11756175/8388608)⟩⟩)) (.empty ⟨1, (27426097/16777216), ⟨(89/64), 12, (686306565/16777216)⟩, ⟨(89/32), 12, (97919937/16777216)⟩⟩)) (.empty ⟨1, (27426097/16777216), ⟨(89/64), 23, (1049505685/8388608)⟩, ⟨(89/32), 23, (84100301/4194304)⟩⟩))
private theorem checked106 : OrdinaryEvidence p106 ⟨1, 45⟩ :=
  .angular cover106 (by decide +kernel)

private def p108 : TraceProfile := ⟨⟨11, 7, (38277/65536), (15843/65536), (17719/65536), (1443706292/10000000000), ⟨(11/8), (45/32)⟩⟩, 0, 5, 3⟩
private def pos108 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(279891/131072), (397753/524288), (501155/524288), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1323207/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (22955/16384), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (813223/524288), false⟩))
private def neg108 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(524349/524288), (61/524288), (148313/131072), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (604819/524288), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (615197/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (158315/131072), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1324329/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1408155/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1518855/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103427/65536), true⟩))
private theorem checked108 : OrdinaryEvidence p108 ⟨1, 45⟩ :=
  .rays pos108 neg108 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p109 : TraceProfile := ⟨⟨11, 7, (57577/65536), (14897/32768), (4857/16384), (-944887052/10000000000), ⟨(177/128), (45/32)⟩⟩, 0, 5, 3⟩
private def cover109 : RadialCover := (.split (.split (.split (.split (.split (.split (.guarded ⟨(35301/65536), (27920253/16777216), ⟨(177/128), 1, (22129259/16777216)⟩, ⟨(177/64), (6248277/4194304), (5639449/8388608)⟩⟩ (.ends ⟨(27/16), (1097331/2097152), (17788227/16777216), (2769481/8388608), (3335679/4194304)⟩ ⟨(27/16), (1097331/2097152), (13996485/16777216), (-8388607/8388608), 0⟩)) (.guarded ⟨(83407/131072), (27920253/16777216), ⟨(177/128), (27/16), (26508919/16777216)⟩, ⟨(177/64), (14763039/8388608), (2454803/4194304)⟩⟩ (.ends ⟨(31787849/16777216), (10721687/16777216), (4433889/4194304), (2280863/16777216), (6410931/8388608)⟩ ⟨(15970901/8388608), (5401373/8388608), (15185213/16777216), (-8388607/8388608), 0⟩))) (.guarded ⟨(12663/16384), (27920253/16777216), ⟨(45/32), (19/8), (16991439/8388608)⟩, ⟨(177/64), (19/8), (1831967/4194304)⟩⟩ (.ends ⟨(19/8), (14512249/16777216), (17889047/16777216), (-4596957/16777216), (5119215/8388608)⟩ ⟨(19/8), (14512249/16777216), (16701297/16777216), (-8388607/8388608), 0⟩))) (.empty ⟨1, (27920253/16777216), ⟨(45/32), (15/4), (63974817/16777216)⟩, ⟨(45/16), (15/4), (2697197/16777216)⟩⟩)) (.empty ⟨1, (27920253/16777216), ⟨(45/32), (13/2), (216660141/16777216)⟩, ⟨(45/16), (13/2), (23202609/16777216)⟩⟩)) (.empty ⟨1, (27920253/16777216), ⟨(45/32), 12, (684718895/16777216)⟩, ⟨(45/16), 12, (97398835/16777216)⟩⟩)) (.empty ⟨1, (27920253/16777216), ⟨(45/32), 23, (2096626869/16777216)⟩, ⟨(45/16), 23, (83896129/4194304)⟩⟩))
private theorem checked109 : OrdinaryEvidence p109 ⟨1, 45⟩ :=
  .angular cover109 (by decide +kernel)

private def p111 : TraceProfile := ⟨⟨11, 7, (8709/16384), (8129/32768), (4915/16384), (706329592/10000000000), ⟨(5/4), (41/32)⟩⟩, 0, 5, 3⟩
private def pos111 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(522229/262144), (180673/262144), (998687/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (531075/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (298285/262144), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1327797/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1471583/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1627787/1048576), false⟩))
private def neg111 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (300381/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1223091/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (630201/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1319667/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (351235/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1516819/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1653617/1048576), true⟩))
private theorem checked111 : OrdinaryEvidence p111 ⟨1, 45⟩ :=
  .rays pos111 neg111 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p112 : TraceProfile := ⟨⟨11, 7, (52093/65536), (6221/16384), (21697/65536), (-1398477922/10000000000), ⟨(5/4), (163/128)⟩⟩, 0, 5, 3⟩
private def cover112 : RadialCover := (.split (.split (.guarded ⟨(44481/131072), (23823581/16777216), ⟨(5/4), 1, (25621461/16777216)⟩, ⟨(5/2), 1, (5740177/8388608)⟩⟩ (.ends ⟨(915421/524288), (9350663/16777216), (18214739/16777216), (6425123/16777216), (14578419/16777216)⟩ ⟨(31264069/16777216), (2610735/4194304), (15559277/16777216), (-8388607/8388608), 0⟩)) (.empty ⟨1, (23823581/16777216), ⟨(163/128), 12, (349128319/8388608)⟩, ⟨(163/64), 12, (101860307/16777216)⟩⟩)) (.empty ⟨1, (23823581/16777216), ⟨(163/128), 23, (1058463259/8388608)⟩, ⟨(163/64), 23, (342549331/16777216)⟩⟩))
private theorem checked112 : OrdinaryEvidence p112 ⟨1, 45⟩ :=
  .angular cover112 (by decide +kernel)

private def p114 : TraceProfile := ⟨⟨11, 7, (35267/65536), (16211/65536), (19405/65536), (800394323/10000000000), ⟨(81/64), (83/64)⟩⟩, 0, 5, 3⟩
private def pos114 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(2107353/1048576), (365953/524288), (999079/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (331807/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1471277/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (406905/262144), false⟩))
private def neg114 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1202555/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (612009/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (157647/131072), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1320255/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1405345/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1517075/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1653769/1048576), true⟩))
private theorem checked114 : OrdinaryEvidence p114 ⟨1, 45⟩ :=
  .rays pos114 neg114 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p115 : TraceProfile := ⟨⟨11, 7, (52739/65536), (6203/16384), (2677/8192), (-1307429315/10000000000), ⟨(81/64), (165/128)⟩⟩, 0, 5, 3⟩
private def cover115 : RadialCover := (.split (.split (.split (.guarded ⟨(48019/131072), (24293213/16777216), ⟨(81/64), 1, (12577467/8388608)⟩, ⟨(81/32), 1, (11479323/16777216)⟩⟩ (.ends ⟨(29711113/16777216), (9588169/16777216), (18199865/16777216), (3038213/8388608), (7275455/8388608)⟩ ⟨(31517339/16777216), (10578305/16777216), (15557283/16777216), (-8388607/8388608), 0⟩)) (.empty ⟨1, (24293213/16777216), ⟨(165/128), (13/2), (224544265/16777216)⟩, ⟨(165/64), (13/2), (25561771/16777216)⟩⟩)) (.empty ⟨1, (24293213/16777216), ⟨(165/128), 12, (174164741/4194304)⟩, ⟨(165/64), 12, (50665831/8388608)⟩⟩)) (.empty ⟨1, (24293213/16777216), ⟨(165/128), 23, (2114534633/16777216)⟩, ⟨(165/64), 23, (170863621/8388608)⟩⟩))
private theorem checked115 : OrdinaryEvidence p115 ⟨1, 45⟩ :=
  .angular cover115 (by decide +kernel)

private def p123 : TraceProfile := ⟨⟨11, 7, (4919/8192), (7849/32768), (17157/65536), (1712807718/10000000000), ⟨(45/32), (93/64)⟩⟩, 0, 5, 3⟩
private def pos123 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1145275/524288), (819315/1048576), (1002735/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (129567/131072), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (295227/262144), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (660731/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (734095/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1625941/1048576), false⟩))
private def neg123 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(75/64), (83155/524288), (1200487/1048576), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (605807/524288), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1232179/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (634011/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (165685/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1408951/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1519361/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (827567/524288), true⟩))
private theorem checked123 : OrdinaryEvidence p123 ⟨1, 45⟩ :=
  .rays pos123 neg123 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p124 : TraceProfile := ⟨⟨11, 7, (10053/16384), (15579/65536), (8361/32768), (1888345966/10000000000), ⟨(23/16), (95/64)⟩⟩, 0, 5, 3⟩
private def pos124 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(582303/262144), (418433/524288), (125479/131072), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (147325/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (660145/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (91723/65536), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (406401/262144), false⟩))
private def neg124 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(75/64), (83155/524288), (1202555/1048576), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (1213571/1048576), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (616975/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (634757/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (41457/32768), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1409745/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1519867/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1655437/1048576), true⟩))
private theorem checked124 : OrdinaryEvidence p124 ⟨1, 45⟩ :=
  .rays pos124 neg124 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p125 : TraceProfile := ⟨⟨11, 7, (39997/65536), (15609/65536), (16829/65536), (1799549512/10000000000), ⟨(23/16), (47/32)⟩⟩, 0, 5, 3⟩
private def pos125 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1157907/524288), (830817/1048576), (502193/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1034009/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (589879/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1320877/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1467879/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1625773/1048576), false⟩))
private def neg125 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(75/64), (83155/524288), (1202555/1048576), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (1213571/1048576), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (616975/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (634757/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (41457/32768), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1409745/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1519867/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1655437/1048576), true⟩))
private theorem checked125 : OrdinaryEvidence p125 ⟨1, 45⟩ :=
  .rays pos125 neg125 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p126 : TraceProfile := ⟨⟨11, 7, (60157/65536), (29353/65536), (18453/65536), (-700758307/10000000000), ⟨(185/128), (47/32)⟩⟩, 0, 5, 3⟩
private def cover126 : RadialCover := (.split (.split (.split (.split (.split (.split (.guarded ⟨(79869/131072), (29928735/16777216), ⟨(185/128), 1, (10480089/8388608)⟩, ⟨(185/64), (27/16), (10999093/16777216)⟩⟩ (.ends ⟨(27/16), (1097331/2097152), (17618853/16777216), (81969/262144), (6317801/8388608)⟩ ⟨(27/16), (1097331/2097152), (13502897/16777216), (-8388607/8388608), 0⟩)) (.guarded ⟨(11099/16384), (29928735/16777216), ⟨(185/128), (27/16), (770433/524288)⟩, ⟨(185/64), (2053315/1048576), (4883929/8388608)⟩⟩ (.ends ⟨(16484683/8388608), (11333967/16777216), (8847695/8388608), (1588865/16777216), (12285649/16777216)⟩ ⟨(33021223/16777216), (11360335/16777216), (15193215/16777216), (-8388607/8388608), 0⟩))) (.guarded ⟨(51871/65536), (29928735/16777216), ⟨(47/32), (19/8), (32014923/16777216)⟩, ⟨(185/64), (19/8), (7314529/16777216)⟩⟩ (.ends ⟨(19/8), (14512249/16777216), (8896147/8388608), (-4571045/16777216), (9866037/16777216)⟩ ⟨(19/8), (14512249/16777216), (16542933/16777216), (-8388607/8388608), 0⟩))) (.empty ⟨1, (29928735/16777216), ⟨(47/32), (15/4), (7664309/2097152)⟩, ⟨(47/16), (15/4), (1077015/8388608)⟩⟩)) (.empty ⟨1, (29928735/16777216), ⟨(47/32), (13/2), (53124329/4194304)⟩, ⟨(47/16), (13/2), (2747333/2097152)⟩⟩)) (.empty ⟨1, (29928735/16777216), ⟨(47/32), 12, (21199425/524288)⟩, ⟨(47/16), 12, (5957785/1048576)⟩⟩)) (.empty ⟨1, (29928735/16777216), ⟨(47/32), 23, (1043549363/8388608)⟩, ⟨(47/16), 23, (332324991/16777216)⟩⟩))
private theorem checked126 : OrdinaryEvidence p126 ⟨1, 45⟩ :=
  .angular cover126 (by decide +kernel)

private def p128 : TraceProfile := ⟨⟨11, 7, (11825/16384), (15549/65536), (1215/4096), (1156353010/10000000000), ⟨(93/64), (95/64)⟩⟩, 0, 5, 3⟩
private def pos128 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1138581/524288), (50823/65536), (496941/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1031445/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (147325/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (660145/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (91723/65536), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (406401/262144), false⟩))
private def neg128 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (596005/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1234829/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (79391/65536), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (663597/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1410141/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1520119/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (413897/262144), true⟩))
private theorem checked128 : OrdinaryEvidence p128 ⟨1, 45⟩ :=
  .rays pos128 neg128 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p129 : TraceProfile := ⟨⟨11, 7, (60803/65536), (29239/65536), (9109/32768), (-637198287/10000000000), ⟨(187/128), (95/64)⟩⟩, 0, 5, 3⟩
private def cover129 : RadialCover := (.split (.split (.split (.split (.split (.split (.guarded ⟨(41027/65536), (30438745/16777216), ⟨(187/128), 1, (646329/524288)⟩, ⟨(187/64), (27/16), (10921749/16777216)⟩⟩ (.ends ⟨(27/16), (1097331/2097152), (8787019/8388608), (324297/1048576), (12441539/16777216)⟩ ⟨(27/16), (1097331/2097152), (13360699/16777216), (-8388607/8388608), 0⟩)) (.guarded ⟨(45021/65536), (30438745/16777216), ⟨(187/128), (27/16), (24209637/16777216)⟩, ⟨(187/64), (8418927/4194304), (4873059/8388608)⟩⟩ (.ends ⟨(33285027/16777216), (5746917/8388608), (4421567/4194304), (1408599/16777216), (12148779/16777216)⟩ ⟨(33285027/16777216), (5746917/8388608), (15193645/16777216), (-8388607/8388608), 0⟩))) (.guarded ⟨(26089/32768), (30438745/16777216), ⟨(95/64), (19/8), (31509523/16777216)⟩, ⟨(187/64), (19/8), (7312947/16777216)⟩⟩ (.ends ⟨(19/8), (14512249/16777216), (17766575/16777216), (-1141755/4194304), (610501/1048576)⟩ ⟨(19/8), (14512249/16777216), (16501883/16777216), (-8388607/8388608), 0⟩))) (.empty ⟨1, (30438745/16777216), ⟨(95/64), (15/4), (3790989/1048576)⟩, ⟨(95/32), (15/4), (31645/262144)⟩⟩)) (.empty ⟨1, (30438745/16777216), ⟨(95/64), (13/2), (52865301/4194304)⟩, ⟨(95/32), (13/2), (5419115/4194304)⟩⟩)) (.empty ⟨1, (30438745/16777216), ⟨(95/64), 12, (338400313/8388608)⟩, ⟨(95/32), 12, (23702133/4194304)⟩⟩)) (.empty ⟨1, (30438745/16777216), ⟨(95/64), 23, (521179789/4194304)⟩, ⟨(95/32), 23, (331511919/16777216)⟩⟩))
private theorem checked129 : OrdinaryEvidence p129 ⟨1, 45⟩ :=
  .angular cover129 (by decide +kernel)

private def p131 : TraceProfile := ⟨⟨11, 7, (49313/65536), (7651/32768), (9237/32768), (1503553571/10000000000), ⟨(97/64), (99/64)⟩⟩, 0, 5, 3⟩
private def pos131 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(2354945/1048576), (848387/1048576), (996277/1048576), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (1466319/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1624929/1048576), false⟩))
private def neg131 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(524349/524288), (61/524288), (598147/524288), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (76149/65536), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (619155/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (636599/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (332365/262144), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1411719/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1521125/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (12939/8192), true⟩))
private theorem checked131 : OrdinaryEvidence p131 ⟨1, 45⟩ :=
  .rays pos131 neg131 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p132 : TraceProfile := ⟨⟨11, 7, (63383/65536), (28773/65536), (17313/65536), (-299433678/10000000000), ⟨(195/128), (99/64)⟩⟩, 0, 5, 3⟩
private def cover132 : RadialCover := (.guarded ⟨(89455/131072), (32509909/16777216), ⟨(195/128), (17443725/16777216), (4966103/4194304)⟩, ⟨(195/64), (17443725/8388608), (10504149/16777216)⟩⟩ (.ends ⟨(34438509/16777216), (3016349/4194304), (17790195/16777216), (1624259/16777216), (12204817/16777216)⟩ ⟨(34438509/16777216), (3016349/4194304), (3805167/4194304), (-8388607/8388608), 0⟩))
private theorem checked132 : OrdinaryEvidence p132 ⟨1, 45⟩ :=
  .angular cover132 (by decide +kernel)

private def p134 : TraceProfile := ⟨⟨11, 7, (6227/8192), (15239/65536), (18241/65536), (1589133761/10000000000), ⟨(49/32), (25/16)⟩⟩, 0, 5, 3⟩
private def pos134 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(296821/131072), (837/1024), (996905/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (254503/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1172709/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1317333/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (733003/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (203095/131072), false⟩))
private def neg134 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(524349/524288), (61/524288), (1197353/1048576), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (304833/262144), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1239171/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1273927/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (665011/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (88257/65536), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (47543/32768), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (828171/524288), true⟩))
private theorem checked134 : OrdinaryEvidence p134 ⟨1, 45⟩ :=
  .rays pos134 neg134 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p135 : TraceProfile := ⟨⟨11, 7, (16007/16384), (28655/65536), (2137/8192), (-216153621/10000000000), ⟨(197/128), (25/16)⟩⟩, 0, 5, 3⟩
private def cover135 : RadialCover := (.split (.guarded ⟨(91129/131072), (8258853/4194304), ⟨(197/128), (17952413/16777216), (19661235/16777216)⟩, ⟨(197/64), (17952413/8388608), (10396711/16777216)⟩⟩ (.ends ⟨(17404461/8388608), (3061221/4194304), (4442767/4194304), (672813/8388608), (6009963/8388608)⟩ ⟨(17404461/8388608), (3061221/4194304), (7624129/8388608), (-8388607/8388608), 0⟩)) (.empty ⟨1, (8258853/4194304), ⟨(25/16), 23, (2072836125/16777216)⟩, ⟨(25/8), 23, (163728717/8388608)⟩⟩))
private theorem checked135 : OrdinaryEvidence p135 ⟨1, 45⟩ :=
  .angular cover135 (by decide +kernel)

def rowsPart02 : Nat → Option (OrdinaryRow ⟨1, 45⟩)
  | 70 => some ⟨p70, checked70⟩
  | 71 => some ⟨p71, checked71⟩
  | 73 => some ⟨p73, checked73⟩
  | 74 => some ⟨p74, checked74⟩
  | 75 => some ⟨p75, checked75⟩
  | 76 => some ⟨p76, checked76⟩
  | 77 => some ⟨p77, checked77⟩
  | 78 => some ⟨p78, checked78⟩
  | 79 => some ⟨p79, checked79⟩
  | 80 => some ⟨p80, checked80⟩
  | 81 => some ⟨p81, checked81⟩
  | 82 => some ⟨p82, checked82⟩
  | 83 => some ⟨p83, checked83⟩
  | 84 => some ⟨p84, checked84⟩
  | 85 => some ⟨p85, checked85⟩
  | 86 => some ⟨p86, checked86⟩
  | 87 => some ⟨p87, checked87⟩
  | 88 => some ⟨p88, checked88⟩
  | 89 => some ⟨p89, checked89⟩
  | 90 => some ⟨p90, checked90⟩
  | 91 => some ⟨p91, checked91⟩
  | 92 => some ⟨p92, checked92⟩
  | 93 => some ⟨p93, checked93⟩
  | 94 => some ⟨p94, checked94⟩
  | 96 => some ⟨p96, checked96⟩
  | 97 => some ⟨p97, checked97⟩
  | 99 => some ⟨p99, checked99⟩
  | 100 => some ⟨p100, checked100⟩
  | 102 => some ⟨p102, checked102⟩
  | 103 => some ⟨p103, checked103⟩
  | 105 => some ⟨p105, checked105⟩
  | 106 => some ⟨p106, checked106⟩
  | 108 => some ⟨p108, checked108⟩
  | 109 => some ⟨p109, checked109⟩
  | 111 => some ⟨p111, checked111⟩
  | 112 => some ⟨p112, checked112⟩
  | 114 => some ⟨p114, checked114⟩
  | 115 => some ⟨p115, checked115⟩
  | 123 => some ⟨p123, checked123⟩
  | 124 => some ⟨p124, checked124⟩
  | 125 => some ⟨p125, checked125⟩
  | 126 => some ⟨p126, checked126⟩
  | 128 => some ⟨p128, checked128⟩
  | 129 => some ⟨p129, checked129⟩
  | 131 => some ⟨p131, checked131⟩
  | 132 => some ⟨p132, checked132⟩
  | 134 => some ⟨p134, checked134⟩
  | 135 => some ⟨p135, checked135⟩
  | _ => none

end Borcea.LowDegreeCover.Degree5Local
