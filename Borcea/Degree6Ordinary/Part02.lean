import Borcea.OrdinaryRowData

namespace Borcea.LowDegreeCover.Degree6Ordinary

open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular
set_option maxRecDepth 32768
set_option maxHeartbeats 0

private def p88 : TraceProfile := ⟨⟨11, 7, (23633/65536), (22147/65536), (20313/65536), (780351369/10000000000), ⟨(39/32), (79/64)⟩⟩, 0, 6, 4⟩
private def pos88 : OrdinaryRays.Certificate := (.terminal ⟨(232585/131072), (75171/131072), (960247/1048576), false⟩)
private def neg88 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(704451/524288), (154863/524288), (599719/524288), true⟩) (.split (.terminal ⟨(1526889/1048576), (394055/1048576), (150853/131072), true⟩) (.terminal ⟨(1589309/1048576), (109017/262144), (1210625/1048576), true⟩))) (.terminal ⟨(442429/262144), (548811/1048576), (152653/131072), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (314711/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (659243/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (702065/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379077/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (25833/16384), true⟩))
private theorem checked88 : OrdinaryEvidence p88 ⟨1, 45⟩ :=
  .rays pos88 neg88 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p89 : TraceProfile := ⟨⟨11, 7, (7677/32768), (22039/65536), (28871/65536), (-2191831820/10000000000), ⟨(25/32), (13/16)⟩⟩, 0, 6, 4⟩
private def pos89 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(728177/524288), (344461/1048576), (484603/524288), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (740303/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (816379/524288), false⟩))
private def neg89 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(617413/524288), (10715/65536), (577145/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (298273/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (617859/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (650621/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1392477/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1509037/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (824507/524288), true⟩))
private theorem checked89 : OrdinaryEvidence p89 ⟨1, 45⟩ :=
  .rays pos89 neg89 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p90 : TraceProfile := ⟨⟨11, 7, (15655/65536), (22131/65536), (7131/16384), (-2079802607/10000000000), ⟨(51/64), (53/64)⟩⟩, 0, 6, 4⟩
private def pos90 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(734667/524288), (353765/1048576), (968425/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1343679/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1480311/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (816297/524288), false⟩))
private def neg90 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1243033/1048576), (89193/524288), (578127/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (149271/131072), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (618295/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (650941/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1392903/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (377325/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103073/65536), true⟩))
private theorem checked90 : OrdinaryEvidence p90 ⟨1, 45⟩ :=
  .rays pos90 neg90 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p91 : TraceProfile := ⟨⟨11, 7, (17461/65536), (22501/65536), (26481/65536), (-1410743126/10000000000), ⟨(57/64), (59/64)⟩⟩, 0, 6, 4⟩
private def pos91 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1550809/1048576), (205177/524288), (964503/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (1106129/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (608261/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (335121/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (739265/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815803/524288), false⟩))
private def neg91 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1297175/1048576), (223091/1048576), (292001/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1200503/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1241745/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (652841/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1395445/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (755437/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650095/1048576), true⟩))
private theorem checked91 : OrdinaryEvidence p91 ⟨1, 45⟩ :=
  .rays pos91 neg91 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p92 : TraceProfile := ⟨⟨11, 7, (8881/32768), (22535/65536), (26149/65536), (-1300384063/10000000000), ⟨(29/32), (15/16)⟩⟩, 0, 6, 4⟩
private def pos92 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(1564975/1048576), (419889/1048576), (963979/1048576), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (151945/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (334987/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184779/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815721/524288), false⟩))
private def neg92 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1307041/1048576), (57759/262144), (584979/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (300385/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (38831/32768), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1306309/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (697933/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (47223/32768), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650249/1048576), true⟩))
private theorem checked92 : OrdinaryEvidence p92 ⟨1, 45⟩ :=
  .rays pos92 neg92 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p95 : TraceProfile := ⟨⟨11, 7, (3989/16384), (11107/32768), (14089/32768), (-1967906904/10000000000), ⟨(13/16), (27/32)⟩⟩, 0, 6, 4⟩
private def pos95 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(741301/524288), (363191/1048576), (483853/524288), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (610633/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (671575/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1480015/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (816215/524288), false⟩))
private def neg95 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1251741/1048576), (92853/524288), (579119/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (597619/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (618729/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (162815/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1393329/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1509563/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1649323/1048576), true⟩))
private theorem checked95 : OrdinaryEvidence p95 ⟨1, 45⟩ :=
  .rays pos95 neg95 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p96 : TraceProfile := ⟨⟨11, 7, (16257/65536), (22287/65536), (13917/32768), (-1855725158/10000000000), ⟨(53/64), (55/64)⟩⟩, 0, 6, 4⟩
private def pos96 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1496027/1048576), (372643/1048576), (241755/262144), false⟩) (.terminal ⟨(442429/262144), (548811/1048576), (127593/131072), false⟩)) (.terminal ⟨(311357/131072), (453611/524288), (556401/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (610163/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1342619/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1479719/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1632265/1048576), false⟩))
private def neg96 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(315117/262144), (192991/1048576), (1160203/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (598151/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (619161/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (325789/262144), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (696877/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (754913/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (824739/524288), true⟩))
private theorem checked96 : OrdinaryEvidence p96 ⟨1, 45⟩ :=
  .rays pos96 neg96 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p99 : TraceProfile := ⟨⟨11, 7, (8053/32768), (5563/16384), (14003/32768), (-1976326775/10000000000), ⟨(53/64), (27/32)⟩⟩, 0, 6, 4⟩
private def pos99 : OrdinaryRays.Certificate := (.terminal ⟨(1485999/1048576), (365591/1048576), (968489/1048576), false⟩)
private def neg99 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(313163/262144), (186469/1048576), (579797/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (598151/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (619161/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (325789/262144), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (696877/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (754913/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (824739/524288), true⟩))
private theorem checked99 : OrdinaryEvidence p99 ⟨1, 45⟩ :=
  .rays pos99 neg99 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p100 : TraceProfile := ⟨⟨11, 7, (16859/65536), (11205/32768), (27153/65536), (-1632558569/10000000000), ⟨(55/64), (57/64)⟩⟩, 0, 6, 4⟩
private def pos100 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(1523209/1048576), (97881/262144), (482859/524288), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (1218433/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (670777/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1479125/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (25499/16384), false⟩))
private def neg100 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1278469/1048576), (51965/262144), (291029/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1198413/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1240041/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1304423/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1394601/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1510351/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (824893/524288), true⟩))
private theorem checked100 : OrdinaryEvidence p100 ⟨1, 45⟩ :=
  .rays pos100 neg100 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p101 : TraceProfile := ⟨⟨11, 7, (2145/8192), (22459/65536), (26815/65536), (-1521393011/10000000000), ⟨(7/8), (29/32)⟩⟩, 0, 6, 4⟩
private def pos101 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(768489/524288), (6265/16384), (60319/65536), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (276955/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (152185/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (335255/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (369707/262144), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1631771/1048576), false⟩))
private def neg101 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(643983/524288), (53905/262144), (1166081/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1199461/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1240895/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (652527/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (87189/65536), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1510613/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1649941/1048576), true⟩))
private theorem checked101 : OrdinaryEvidence p101 ⟨1, 45⟩ :=
  .rays pos101 neg101 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p105 : TraceProfile := ⟨⟨11, 7, (2051/8192), (22321/65536), (27663/65536), (-1864283002/10000000000), ⟨(27/32), (55/64)⟩⟩, 0, 6, 4⟩
private def pos105 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(749639/524288), (374919/1048576), (967773/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (556401/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (610163/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1342619/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1479719/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1632265/1048576), false⟩))
private def neg105 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(630757/524288), (193861/1048576), (1161555/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (74835/65536), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (77449/65536), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1303791/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (697089/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1510089/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (51551/32768), true⟩))
private theorem checked105 : OrdinaryEvidence p105 ⟨1, 45⟩ :=
  .rays pos105 neg105 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p107 : TraceProfile := ⟨⟨11, 7, (16709/65536), (11191/32768), (13661/32768), (-1751999053/10000000000), ⟨(55/64), (7/8)⟩⟩, 0, 6, 4⟩
private def pos107 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(756567/524288), (192283/524288), (241797/262144), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (609691/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1342087/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (739711/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1632101/1048576), false⟩))
private def neg107 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1270525/1048576), (50331/262144), (1163509/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1198413/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1240041/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1304423/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1394601/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1510351/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (824893/524288), true⟩))
private theorem checked107 : OrdinaryEvidence p107 ⟨1, 45⟩ :=
  .rays pos107 neg107 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p108 : TraceProfile := ⟨⟨11, 7, (8505/32768), (22435/65536), (3373/8192), (-1640119228/10000000000), ⟨(7/8), (57/64)⟩⟩, 0, 6, 4⟩
private def pos108 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(763317/524288), (393879/1048576), (966517/1048576), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (1479125/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (25499/16384), false⟩))
private def neg108 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1279735/1048576), (104449/524288), (582729/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1199461/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1240895/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (652527/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (87189/65536), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1510613/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1649941/1048576), true⟩))
private theorem checked108 : OrdinaryEvidence p108 ⟨1, 45⟩ :=
  .rays pos108 neg108 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p110 : TraceProfile := ⟨⟨11, 7, (4403/16384), (22519/65536), (26315/65536), (-1417554673/10000000000), ⟨(29/32), (59/64)⟩⟩, 0, 6, 4⟩
private def pos110 : OrdinaryRays.Certificate := (.split (.terminal ⟨(1554639/1048576), (412941/1048576), (241351/262144), false⟩) (.terminal ⟨(24125053/1048576), (205509/65536), (815803/524288), false⟩))
private def neg110 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(324683/262144), (224349/1048576), (584671/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (300385/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (38831/32768), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1306309/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (697933/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (47223/32768), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650249/1048576), true⟩))
private theorem checked110 : OrdinaryEvidence p110 ⟨1, 45⟩ :=
  .rays pos110 neg110 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p113 : TraceProfile := ⟨⟨11, 7, (17311/65536), (22481/65536), (3331/8192), (-1528651136/10000000000), ⟨(57/64), (29/32)⟩⟩, 0, 6, 4⟩
private def pos113 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1540609/1048576), (403435/1048576), (965955/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (276955/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (152185/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (335255/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (369707/262144), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1631771/1048576), false⟩))
private def neg113 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(644517/524288), (108245/524288), (1167395/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1200503/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1241745/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (652841/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1395445/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (755437/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650095/1048576), true⟩))
private theorem checked113 : OrdinaryEvidence p113 ⟨1, 45⟩ :=
  .rays pos113 neg113 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p116 : TraceProfile := ⟨⟨11, 7, (17913/65536), (11275/32768), (203/512), (-1306838298/10000000000), ⟨(59/64), (15/16)⟩⟩, 0, 6, 4⟩
private def pos116 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(784275/524288), (211141/524288), (964823/1048576), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (151945/131072), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (334987/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184779/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815721/524288), false⟩))
private def neg116 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(654159/524288), (58015/262144), (1171261/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1202571/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (310859/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1306935/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1396287/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1511397/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650403/1048576), true⟩))
private theorem checked116 : OrdinaryEvidence p116 ⟨1, 45⟩ :=
  .rays pos116 neg116 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p119 : TraceProfile := ⟨⟨11, 7, (1383/4096), (22395/65536), (21685/65536), (381764846/10000000000), ⟨(9/8), (75/64)⟩⟩, 0, 6, 4⟩
private def pos119 : OrdinaryRays.Certificate := (.terminal ⟨(1789341/1048576), (560375/1048576), (958835/1048576), false⟩)
private def neg119 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(704451/524288), (154863/524288), (298267/262144), true⟩) (.terminal ⟨(1470199/1048576), (177191/524288), (1197063/1048576), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1215517/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (313525/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1314903/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1401681/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1514767/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652397/1048576), true⟩))
private theorem checked119 : OrdinaryEvidence p119 ⟨1, 45⟩ :=
  .rays pos119 neg119 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p120 : TraceProfile := ⟨⟨11, 7, (20923/65536), (22533/65536), (11423/32768), (-224501471/10000000000), ⟨(69/64), (35/32)⟩⟩, 0, 6, 4⟩
private def pos120 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(1716309/1048576), (516679/1048576), (30031/32768), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (602839/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1334507/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (46101/32768), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (814893/524288), false⟩))
private def neg120 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1228739/1048576), (83129/524288), (588681/524288), true⟩) (.terminal ⟨(1408963/1048576), (77443/262144), (1189809/1048576), true⟩)) (.terminal ⟨(97/64), (109007/262144), (300381/262144), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (606301/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1251687/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (656545/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1400447/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (756997/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (825969/524288), true⟩))
private theorem checked120 : OrdinaryEvidence p120 ⟨1, 45⟩ :=
  .rays pos120 neg120 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p122 : TraceProfile := ⟨⟨11, 7, (715/2048), (2785/8192), (5247/16384), (579857306/10000000000), ⟨(75/64), (77/64)⟩⟩, 0, 6, 4⟩
private def pos122 : OrdinaryRays.Certificate := (.split (.terminal ⟨(228093/131072), (580919/1048576), (959477/1048576), false⟩) (.terminal ⟨(24125053/1048576), (205509/65536), (814311/524288), false⟩))
private def neg122 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(704451/524288), (154863/524288), (598139/524288), true⟩) (.terminal ⟨(1498079/1048576), (374081/1048576), (600987/524288), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1218391/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1256485/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658351/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1402909/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1515539/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652855/1048576), true⟩))
private theorem checked122 : OrdinaryEvidence p122 ⟨1, 45⟩ :=
  .rays pos122 neg122 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p123 : TraceProfile := ⟨⟨11, 7, (23181/65536), (22229/65536), (20715/65536), (697714106/10000000000), ⟨(19/16), (39/32)⟩⟩, 0, 6, 4⟩
private def pos123 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(1837549/1048576), (588251/1048576), (239651/262144), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (736403/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628455/1048576), false⟩))
private def neg123 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(704451/524288), (154863/524288), (1197337/1048576), true⟩) (.terminal ⟨(188857/131072), (191493/524288), (601901/524288), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1219339/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1257275/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658649/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1403317/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (378949/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103313/65536), true⟩))
private theorem checked123 : OrdinaryEvidence p123 ⟨1, 45⟩ :=
  .rays pos123 neg123 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p124 : TraceProfile := ⟨⟨11, 7, (23031/65536), (16449/65536), (8653/32768), (1427119071/10000000000), ⟨(75/64), (39/32)⟩⟩, 0, 6, 4⟩
private def pos124 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(2056845/1048576), (176617/262144), (251243/262144), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (267653/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (37419/32768), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (166257/131072), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (736403/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628455/1048576), false⟩))
private def neg124 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1665313/1048576), (485051/1048576), (606119/524288), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (1256485/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (658351/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1402909/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1515539/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1652855/1048576), true⟩))
private theorem checked124 : OrdinaryEvidence p124 ⟨1, 45⟩ :=
  .rays pos124 neg124 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p125 : TraceProfile := ⟨⟨11, 7, (23633/65536), (16369/65536), (4215/16384), (1618999962/10000000000), ⟨(77/64), (5/4)⟩⟩, 0, 6, 4⟩
private def pos125 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(130793/65536), (90573/131072), (502769/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (16663/16384), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1195285/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1328929/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1472195/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628121/1048576), false⟩))
private def neg125 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1693061/1048576), (502379/1048576), (1215827/1048576), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (1258061/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1317893/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350931/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379013/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (206645/131072), true⟩))
private theorem checked125 : OrdinaryEvidence p125 ⟨1, 45⟩ :=
  .rays pos125 neg125 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p126 : TraceProfile := ⟨⟨11, 7, (11967/32768), (2761/8192), (20049/65536), (897713689/10000000000), ⟨(79/64), (5/4)⟩⟩, 0, 6, 4⟩
private def pos126 : OrdinaryRays.Certificate := (.terminal ⟨(58695/32768), (305609/524288), (960531/1048576), false⟩)
private def neg126 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(704451/524288), (154863/524288), (37515/32768), true⟩) (.terminal ⟨(770053/524288), (100773/262144), (1208635/1048576), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (76385/65536), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (157453/131072), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1319077/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (175567/131072), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379141/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1653465/1048576), true⟩))
private theorem checked126 : OrdinaryEvidence p126 ⟨1, 45⟩ :=
  .rays pos126 neg126 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p127 : TraceProfile := ⟨⟨11, 7, (5833/16384), (11101/32768), (5145/16384), (662591703/10000000000), ⟨(77/64), (39/32)⟩⟩, 0, 6, 4⟩
private def pos127 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(921427/524288), (295637/524288), (959897/1048576), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (736403/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1628455/1048576), false⟩))
private def neg127 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1228739/1048576), (83129/524288), (1186491/1048576), true⟩) (.terminal ⟨(1408963/1048576), (77443/262144), (599197/524288), true⟩)) (.split (.terminal ⟨(1513797/1048576), (385025/1048576), (301251/262144), true⟩) (.terminal ⟨(1589309/1048576), (109017/262144), (604817/524288), true⟩))) (.terminal ⟨(442429/262144), (548811/1048576), (305071/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1258061/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1317893/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350931/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379013/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (206645/131072), true⟩))
private theorem checked127 : OrdinaryEvidence p127 ⟨1, 45⟩ :=
  .rays pos127 neg127 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p129 : TraceProfile := ⟨⟨11, 7, (11741/32768), (8195/32768), (8485/32768), (1524909424/10000000000), ⟨(77/64), (79/64)⟩⟩, 0, 6, 4⟩
private def pos129 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(2080155/1048576), (718285/1048576), (251561/262144), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1329493/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1472501/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (12721/8192), false⟩))
private def neg129 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1683009/1048576), (248067/524288), (1215235/1048576), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (1258061/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1317893/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (350931/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (379013/262144), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (206645/131072), true⟩))
private theorem checked129 : OrdinaryEvidence p129 ⟨1, 45⟩ :=
  .rays pos129 neg129 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p134 : TraceProfile := ⟨⟨11, 7, (9107/32768), (11287/32768), (3207/8192), (-1196548560/10000000000), ⟨(15/16), (61/64)⟩⟩, 0, 6, 4⟩
private def pos134 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1582661/1048576), (431673/1048576), (964287/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (275675/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (607297/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1339409/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (738967/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (407819/262144), false⟩))
private def neg134 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1318311/1048576), (240039/1048576), (1173191/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1203597/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (311069/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (653779/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (698353/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (755829/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650557/1048576), true⟩))
private theorem checked134 : OrdinaryEvidence p134 ⟨1, 45⟩ :=
  .rays pos134 neg134 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p138 : TraceProfile := ⟨⟨11, 7, (18515/65536), (353/1024), (25331/65536), (-1086680284/10000000000), ⟨(61/64), (31/32)⟩⟩, 0, 6, 4⟩
private def pos138 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1597121/1048576), (441209/1048576), (120479/131072), false⟩) (.terminal ⟨(442429/262144), (548811/1048576), (500151/524288), false⟩)) (.terminal ⟨(311357/131072), (453611/524288), (550481/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (606811/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (669435/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1477635/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1631111/1048576), false⟩))
private def neg138 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1328447/1048576), (124035/524288), (1175113/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (602309/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (155639/131072), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (327045/262144), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1397125/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1511919/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1650711/1048576), true⟩))
private theorem checked138 : OrdinaryEvidence p138 ⟨1, 45⟩ :=
  .rays pos138 neg138 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p141 : TraceProfile := ⟨⟨11, 7, (19117/65536), (22609/65536), (12345/32768), (-867896771/10000000000), ⟨(63/64), 1⟩⟩, 0, 6, 4⟩
private def pos141 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(1626465/1048576), (115075/262144), (963019/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1337787/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1477037/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1630781/1048576), false⟩))
private def neg141 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1349147/1048576), (264283/1048576), (294733/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (301661/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (155847/131072), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (654709/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (174745/131072), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1512439/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (825509/524288), true⟩))
private theorem checked141 : OrdinaryEvidence p141 ⟨1, 45⟩ :=
  .rays pos141 neg141 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p144 : TraceProfile := ⟨⟨11, 7, (147/512), (5651/16384), (25009/65536), (-977082391/10000000000), ⟨(31/32), (63/64)⟩⟩, 0, 6, 4⟩
private def pos144 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(1611649/1048576), (28169/65536), (15053/16384), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (606323/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1338329/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (184667/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (815473/524288), false⟩))
private def neg144 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1338647/1048576), (128045/524288), (1177021/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1205633/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (622973/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (10225/8192), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1397543/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1512179/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103179/65536), true⟩))
private theorem checked144 : OrdinaryEvidence p144 ⟨1, 45⟩ :=
  .rays pos144 neg144 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p145 : TraceProfile := ⟨⟨11, 7, (9709/32768), (22609/65536), (24375/65536), (-759335137/10000000000), ⟨1, (65/64)⟩⟩, 0, 6, 4⟩
private def pos145 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(820549/524288), (117423/262144), (481301/524288), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (1476737/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1630615/1048576), false⟩))
private def neg145 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(1359593/1048576), (272371/1048576), (295205/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1207649/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (623801/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (655017/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (174797/131072), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1512699/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (412793/262144), true⟩))
private theorem checked145 : OrdinaryEvidence p145 ⟨1, 45⟩ :=
  .rays pos145 neg145 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p147 : TraceProfile := ⟨⟨11, 7, (43653/65536), (15079/65536), (15107/65536), (2569433092/10000000000), ⟨(25/16), (103/64)⟩⟩, 0, 6, 4⟩
private def pos147 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(2486191/1048576), (113157/131072), (1008573/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (252353/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1169087/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (328885/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (183133/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (406063/262144), false⟩))
private def neg147 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1048637/1048576), (61/1048576), (1199449/1048576), true⟩) (.terminal ⟨(1228861/1048576), (83181/524288), (1210625/1048576), true⟩)) (.terminal ⟨(704573/524288), (77477/262144), (1221217/1048576), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (620441/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (637689/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (166393/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1412895/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (760939/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (414161/262144), true⟩))
private theorem checked147 : OrdinaryEvidence p147 ⟨1, 45⟩ :=
  .rays pos147 neg147 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p148 : TraceProfile := ⟨⟨11, 7, (44513/65536), (14951/65536), (14733/65536), (2763913200/10000000000), ⟨(51/32), (105/64)⟩⟩, 0, 6, 4⟩
private def pos148 : OrdinaryRays.Certificate := (.split (.terminal ⟨(1264727/524288), (461673/524288), (1010455/1048576), false⟩) (.terminal ⟨(24125053/1048576), (205509/65536), (1623913/1048576), false⟩))
private def neg148 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(1048637/1048576), (61/1048576), (150191/131072), true⟩) (.terminal ⟨(1228861/1048576), (83181/524288), (75787/65536), true⟩)) (.terminal ⟨(704573/524288), (77477/262144), (305771/262144), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (310645/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (638409/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1332259/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (353419/262144), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (761189/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (103559/65536), true⟩))
private theorem checked148 : OrdinaryEvidence p148 ⟨1, 45⟩ :=
  .rays pos148 neg148 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p149 : TraceProfile := ⟨⟨11, 7, (11451/16384), (3689/16384), (8303/32768), (2753743268/10000000000), ⟨(105/64), (27/16)⟩⟩, 0, 6, 4⟩
private def pos149 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1243507/524288), (905603/1048576), (496631/524288), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (248505/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1162897/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (656259/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (731743/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (405851/262144), false⟩))
private def neg149 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (602309/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (311275/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (639481/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (666961/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (707421/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1523127/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1657395/1048576), true⟩))
private theorem checked149 : OrdinaryEvidence p149 ⟨1, 45⟩ :=
  .rays pos149 neg149 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p150 : TraceProfile := ⟨⟨11, 7, (5833/8192), (7313/32768), (16201/65536), (2916062784/10000000000), ⟨(107/64), (55/32)⟩⟩, 0, 6, 4⟩
private def pos150 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(1263335/524288), (922191/1048576), (994619/1048576), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (655649/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (365713/262144), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1623063/1048576), false⟩))
private def neg150 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (301661/262144), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1246763/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1280379/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (83439/65536), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1415617/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1523625/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1657695/1048576), true⟩))
private theorem checked150 : OrdinaryEvidence p150 ⟨1, 45⟩ :=
  .rays pos150 neg150 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p151 : TraceProfile := ⟨⟨11, 7, (23977/32768), (7215/32768), (61/256), (3155794068/10000000000), ⟨(55/32), (113/64)⟩⟩, 0, 6, 4⟩
private def pos151 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(2586097/1048576), (118321/131072), (498311/524288), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (654727/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (730949/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (202819/131072), false⟩))
private def neg151 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (1209645/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (624617/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1282487/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (668333/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (708387/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1524369/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1658145/1048576), true⟩))
private theorem checked151 : OrdinaryEvidence p151 ⟨1, 45⟩ :=
  .rays pos151 neg151 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p152 : TraceProfile := ⟨⟨11, 7, (24407/32768), (3575/16384), (15241/65536), (3312969393/10000000000), ⟨(7/4), (115/64)⟩⟩, 0, 6, 4⟩
private def pos152 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (121189/131072), false⟩) (.terminal ⟨(1312967/524288), (962597/1048576), (498993/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (288471/262144), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1308217/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1461259/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1622211/1048576), false⟩))
private def neg152 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (605811/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (78179/65536), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1283881/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1337755/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (708771/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1524865/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (414611/262144), true⟩))
private theorem checked152 : OrdinaryEvidence p152 ⟨1, 45⟩ :=
  .rays pos152 neg152 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p153 : TraceProfile := ⟨⟨11, 7, (6263/8192), (14105/65536), (14699/65536), (3545239300/10000000000), ⟨(115/64), (59/32)⟩⟩, 0, 6, 4⟩
private def pos153 : OrdinaryRays.Certificate := (.split (.split (.split (.terminal ⟨(2686175/1048576), (246595/262144), (125013/131072), false⟩) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1306347/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1460299/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1621699/1048576), false⟩))
private def neg153 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (607275/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1253287/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (642977/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1339377/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1418689/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (762803/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (414723/262144), true⟩))
private theorem checked153 : OrdinaryEvidence p153 ⟨1, 45⟩ :=
  .rays pos153 neg153 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p154 : TraceProfile := ⟨⟨11, 7, (12741/16384), (13975/65536), (897/4096), (3697559446/10000000000), ⟨(117/64), (15/8)⟩⟩, 0, 6, 4⟩
private def pos154 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (474797/524288), false⟩) (.terminal ⟨(2726481/1048576), (1001997/1048576), (125191/131072), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (573589/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1305091/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (182457/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (405339/262144), false⟩))
private def neg154 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (38015/32768), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (627443/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (643663/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1340453/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1419451/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1526099/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (829595/524288), true⟩))
private theorem checked154 : OrdinaryEvidence p154 ⟨1, 45⟩ :=
  .rays pos154 neg154 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p155 : TraceProfile := ⟨⟨11, 7, (35675/65536), (18907/65536), (897/4096), (4179339428/10000000000), ⟨(117/64), (15/8)⟩⟩, 0, 6, 4⟩
private def pos155 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(2485277/1048576), (452435/524288), (948397/1048576), false⟩) (.terminal ⟨(311357/131072), (453611/524288), (474923/524288), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (573589/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1305091/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (182457/131072), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (405339/262144), false⟩))
private def neg155 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(1699917/1048576), (63327/131072), (156433/131072), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (643663/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1340453/1048576), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1419451/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1526099/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (829595/524288), true⟩))
private theorem checked155 : OrdinaryEvidence p155 ⟨1, 45⟩ :=
  .rays pos155 neg155 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p156 : TraceProfile := ⟨⟨11, 7, (29353/32768), (12847/65536), (5831/32768), (4988245216/10000000000), ⟨(135/64), (69/32)⟩⟩, 0, 6, 4⟩
private def pos156 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (421837/524288), false⟩) (.terminal ⟨(1547893/524288), (567599/524288), (253743/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1120865/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1293451/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (363449/262144), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (101141/65536), false⟩))
private def neg156 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1251663/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (634379/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (324823/262144), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (84369/65536), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1426201/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (765247/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (830931/524288), true⟩))
private theorem checked156 : OrdinaryEvidence p156 ⟨1, 45⟩ :=
  .rays pos156 neg156 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p157 : TraceProfile := ⟨⟨11, 7, (29783/32768), (12727/65536), (11405/65536), (5123328743/10000000000), ⟨(137/64), (35/16)⟩⟩, 0, 6, 4⟩
private def pos157 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (103157/131072), false⟩) (.terminal ⟨(3137559/1048576), (287313/262144), (1016529/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (279425/262144), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (646059/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (90821/65536), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1617909/1048576), false⟩))
private def neg157 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.split (.terminal ⟨(524349/524288), (61/524288), (617411/524288), true⟩) (.terminal ⟨(704573/524288), (77477/262144), (1253281/1048576), true⟩)) (.terminal ⟨(442429/262144), (548811/1048576), (1270245/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1300581/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (675465/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1426939/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (765489/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1662157/1048576), true⟩))
private theorem checked157 : OrdinaryEvidence p157 ⟨1, 45⟩ :=
  .rays pos157 neg157 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p158 : TraceProfile := ⟨⟨11, 7, (54405/65536), (1683/8192), (13065/65536), (4288522689/10000000000), ⟨(125/64), 2⟩⟩, 0, 6, 4⟩
private def pos158 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (911319/1048576), false⟩) (.terminal ⟨(2889145/1048576), (1062761/1048576), (1007369/1048576), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (1135933/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1299995/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1457069/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1619983/1048576), false⟩))
private def neg158 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1243411/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1261165/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (646363/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (672351/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1422475/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (764031/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1660381/1048576), true⟩))
private theorem checked158 : OrdinaryEvidence p158 ⟨1, 45⟩ :=
  .rays pos158 neg158 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p159 : TraceProfile := ⟨⟨11, 7, (55265/65536), (6669/32768), (12767/65536), (4431925963/10000000000), ⟨(127/64), (65/32)⟩⟩, 0, 6, 4⟩
private def pos159 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (450023/524288), false⟩) (.terminal ⟨(2930155/1048576), (1077541/1048576), (252215/262144), false⟩)) (.terminal ⟨(245821/65536), (693111/524288), (566507/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (649351/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (728209/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (809819/524288), false⟩))
private def neg159 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1245087/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (631353/524288), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1294055/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (168219/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1423225/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (764275/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (830339/524288), true⟩))
private theorem checked159 : OrdinaryEvidence p159 ⟨1, 45⟩ :=
  .rays pos159 neg159 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p160 : TraceProfile := ⟨⟨11, 7, (52255/65536), (6891/32768), (13851/65536), (3922587930/10000000000), ⟨(15/8), (123/64)⟩⟩, 0, 6, 4⟩
private def pos160 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (7315/8192), false⟩) (.split (.terminal ⟨(696799/262144), (256273/262144), (501845/524288), false⟩) (.terminal ⟨(802877/262144), (73355/65536), (1068503/1048576), false⟩))) (.terminal ⟨(245821/65536), (693111/524288), (1143039/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (651597/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1458689/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (810421/524288), false⟩))
private def neg160 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (1219339/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1257263/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1289367/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (167757/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (710295/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1526837/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1659637/1048576), true⟩))
private theorem checked160 : OrdinaryEvidence p160 ⟨1, 45⟩ :=
  .rays pos160 neg160 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p161 : TraceProfile := ⟨⟨11, 7, (53115/65536), (6827/32768), (13529/65536), (4070294567/10000000000), ⟨(61/32), (125/64)⟩⟩, 0, 6, 4⟩
private def pos161 : OrdinaryRays.Certificate := (.split (.split (.terminal ⟨(353487/131072), (1040293/1048576), (1005157/1048576), false⟩) (.terminal ⟨(6293407/524288), (2605939/1048576), (729021/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1620499/1048576), false⟩))
private def neg161 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(262205/262144), (61/262144), (152653/131072), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (78677/65536), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1290717/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (671559/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (710673/524288), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (47729/32768), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1659935/1048576), true⟩))
private theorem checked161 : OrdinaryEvidence p161 ⟨1, 45⟩ :=
  .rays pos161 neg161 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p162 : TraceProfile := ⟨⟨11, 7, (19343/32768), (9023/32768), (12767/65536), (4923791796/10000000000), ⟨(127/64), (65/32)⟩⟩, 0, 6, 4⟩
private def pos162 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(166717/65536), (489527/524288), (238279/262144), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (566507/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (649351/524288), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (728209/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (809819/524288), false⟩))
private def neg162 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(27/16), (274333/524288), (631347/524288), true⟩) (.terminal ⟨(311357/131072), (453611/524288), (1294055/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (168219/131072), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1423225/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (764275/524288), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (830339/524288), true⟩))
private theorem checked162 : OrdinaryEvidence p162 ⟨1, 45⟩ :=
  .rays pos162 neg162 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p163 : TraceProfile := ⟨⟨11, 7, (14139/16384), (411/2048), (12337/65536), (4643501674/10000000000), ⟨(65/32), (133/64)⟩⟩, 0, 6, 4⟩
private def pos163 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.terminal ⟨(311235/131072), (906811/1048576), (881365/1048576), false⟩) (.split (.terminal ⟨(93497/32768), (68713/65536), (505557/524288), false⟩) (.terminal ⟨(802877/262144), (73355/65536), (1046255/1048576), false⟩))) (.terminal ⟨(245821/65536), (693111/524288), (564275/524288), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (324187/262144), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (727719/524288), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1619121/1048576), false⟩))
private def neg163 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (623789/524288), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (316249/262144), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (648017/524288), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (673659/524288), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1424345/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1529281/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (830561/524288), true⟩))
private theorem checked163 : OrdinaryEvidence p163 ⟨1, 45⟩ :=
  .rays pos163 neg163 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

private def p164 : TraceProfile := ⟨⟨11, 7, (7177/8192), (13029/65536), (12061/65536), (4782653264/10000000000), ⟨(33/16), (135/64)⟩⟩, 0, 6, 4⟩
private def pos164 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.terminal ⟨(3033225/1048576), (1113791/1048576), (1012627/1048576), false⟩) (.terminal ⟨(245821/65536), (693111/524288), (1125513/1048576), false⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1295435/1048576), false⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1454783/1048576), false⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (1618775/1048576), false⟩))
private def neg164 : OrdinaryRays.Certificate := (.split (.split (.split (.split (.split (.split (.terminal ⟨(43/32), (309817/1048576), (1249221/1048576), true⟩) (.terminal ⟨(442429/262144), (548811/1048576), (1266509/1048576), true⟩)) (.terminal ⟨(311357/131072), (453611/524288), (1297343/1048576), true⟩)) (.terminal ⟨(245821/65536), (693111/524288), (337089/262144), true⟩)) (.terminal ⟨(6817695/1048576), (1963027/1048576), (1425089/1048576), true⟩)) (.terminal ⟨(6293407/524288), (2605939/1048576), (1529767/1048576), true⟩)) (.terminal ⟨(24125053/1048576), (205509/65536), (830709/524288), true⟩))
private theorem checked164 : OrdinaryEvidence p164 ⟨1, 45⟩ :=
  .rays pos164 neg164 rfl (by decide +kernel) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

def rowsPart02 : Nat → Option (OrdinaryRow ⟨1, 45⟩)
  | 88 => some ⟨p88, checked88⟩
  | 89 => some ⟨p89, checked89⟩
  | 90 => some ⟨p90, checked90⟩
  | 91 => some ⟨p91, checked91⟩
  | 92 => some ⟨p92, checked92⟩
  | 95 => some ⟨p95, checked95⟩
  | 96 => some ⟨p96, checked96⟩
  | 99 => some ⟨p99, checked99⟩
  | 100 => some ⟨p100, checked100⟩
  | 101 => some ⟨p101, checked101⟩
  | 105 => some ⟨p105, checked105⟩
  | 107 => some ⟨p107, checked107⟩
  | 108 => some ⟨p108, checked108⟩
  | 110 => some ⟨p110, checked110⟩
  | 113 => some ⟨p113, checked113⟩
  | 116 => some ⟨p116, checked116⟩
  | 119 => some ⟨p119, checked119⟩
  | 120 => some ⟨p120, checked120⟩
  | 122 => some ⟨p122, checked122⟩
  | 123 => some ⟨p123, checked123⟩
  | 124 => some ⟨p124, checked124⟩
  | 125 => some ⟨p125, checked125⟩
  | 126 => some ⟨p126, checked126⟩
  | 127 => some ⟨p127, checked127⟩
  | 129 => some ⟨p129, checked129⟩
  | 134 => some ⟨p134, checked134⟩
  | 138 => some ⟨p138, checked138⟩
  | 141 => some ⟨p141, checked141⟩
  | 144 => some ⟨p144, checked144⟩
  | 145 => some ⟨p145, checked145⟩
  | 147 => some ⟨p147, checked147⟩
  | 148 => some ⟨p148, checked148⟩
  | 149 => some ⟨p149, checked149⟩
  | 150 => some ⟨p150, checked150⟩
  | 151 => some ⟨p151, checked151⟩
  | 152 => some ⟨p152, checked152⟩
  | 153 => some ⟨p153, checked153⟩
  | 154 => some ⟨p154, checked154⟩
  | 155 => some ⟨p155, checked155⟩
  | 156 => some ⟨p156, checked156⟩
  | 157 => some ⟨p157, checked157⟩
  | 158 => some ⟨p158, checked158⟩
  | 159 => some ⟨p159, checked159⟩
  | 160 => some ⟨p160, checked160⟩
  | 161 => some ⟨p161, checked161⟩
  | 162 => some ⟨p162, checked162⟩
  | 163 => some ⟨p163, checked163⟩
  | 164 => some ⟨p164, checked164⟩
  | _ => none

end Borcea.LowDegreeCover.Degree6Ordinary
