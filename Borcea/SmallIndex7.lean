import Borcea.Degree7Ordinary.Table
import Borcea.CriticalRayDegreeSeven
import Borcea.LowDegreeSupportPath

namespace Borcea.LowDegreeCover.SmallIndex7
open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem extract (id : ℕ) (p : TraceProfile)
    (h : (Degree7Ordinary.rawEntry id).map (fun r => r.p) = some p) : OrdinaryEvidence p Degree7Ordinary.domain := by
  cases e : Degree7Ordinary.rawEntry id with
  | none => simp [e] at h
  | some row =>
    have eq : row.p = p := by simpa [e] using h
    exact eq ▸ row.checked

private def p0 : TraceProfile := ⟨⟨11, 7, (32901/65536), (16449/65536), (20851/65536), (327976477/10000000000), ⟨(75/64), (39/32)⟩⟩, 0, 7, 5⟩
private theorem valid0 : OrdinaryEvidence p0 Degree7Ordinary.domain := extract 0 p0 rfl

private def p1 : TraceProfile := ⟨⟨11, 7, (39501/65536), (16369/65536), (11883/32768), (-218951851/10000000000), ⟨(77/64), (5/4)⟩⟩, 0, 7, 5⟩
private theorem valid1 : OrdinaryEvidence p1 Degree7Ordinary.domain := extract 1 p1 rfl

private def p2 : TraceProfile := ⟨⟨11, 7, (33761/65536), (16369/65536), (20313/65536), (519555270/10000000000), ⟨(77/64), (5/4)⟩⟩, 0, 7, 5⟩
private theorem valid2 : OrdinaryEvidence p2 Degree7Ordinary.domain := extract 2 p2 rfl

private def p3 : TraceProfile := ⟨⟨11, 7, (3575/8192), (16699/65536), (23753/65536), (-659612751/10000000000), ⟨(65/64), (17/16)⟩⟩, 0, 7, 5⟩
private theorem valid3 : OrdinaryEvidence p3 Degree7Ordinary.domain := extract 3 p3 rfl

private def p4 : TraceProfile := ⟨⟨11, 7, (7365/16384), (16673/65536), (23145/65536), (-458395581/10000000000), ⟨(67/64), (35/32)⟩⟩, 0, 7, 5⟩
private theorem valid4 : OrdinaryEvidence p4 Degree7Ordinary.domain := extract 4 p4 rfl

private def p5 : TraceProfile := ⟨⟨11, 7, (5005/16384), (22593/65536), (23753/65536), (-427334805/10000000000), ⟨(65/64), (17/16)⟩⟩, 0, 7, 5⟩
private theorem valid5 : OrdinaryEvidence p5 Degree7Ordinary.domain := extract 5 p5 rfl

private def p6 : TraceProfile := ⟨⟨11, 7, (10311/32768), (11279/32768), (23145/65536), (-205194393/10000000000), ⟨(67/64), (35/32)⟩⟩, 0, 7, 5⟩
private theorem valid6 : OrdinaryEvidence p6 Degree7Ordinary.domain := extract 6 p6 rfl

private def p7 : TraceProfile := ⟨⟨11, 7, (13225/32768), (8349/32768), (25331/65536), (-1169995353/10000000000), ⟨(15/16), (63/64)⟩⟩, 0, 7, 5⟩
private theorem valid7 : OrdinaryEvidence p7 Degree7Ordinary.domain := extract 7 p7 rfl

private def p8 : TraceProfile := ⟨⟨11, 7, (13655/32768), (16711/65536), (12345/32768), (-964694472/10000000000), ⟨(31/32), (65/64)⟩⟩, 0, 7, 5⟩
private theorem valid8 : OrdinaryEvidence p8 Degree7Ordinary.domain := extract 8 p8 rfl

private def p9 : TraceProfile := ⟨⟨11, 7, (18515/65536), (353/1024), (25331/65536), (-965115994/10000000000), ⟨(15/16), (63/64)⟩⟩, 0, 7, 5⟩
private theorem valid9 : OrdinaryEvidence p9 Degree7Ordinary.domain := extract 9 p9 rfl

private def p10 : TraceProfile := ⟨⟨11, 7, (19117/65536), (22609/65536), (12345/32768), (-748454012/10000000000), ⟨(31/32), (65/64)⟩⟩, 0, 7, 5⟩
private theorem valid10 : OrdinaryEvidence p10 Degree7Ordinary.domain := extract 10 p10 rfl

private def p11 : TraceProfile := ⟨⟨11, 7, (30751/65536), (8305/32768), (11129/32768), (-160085186/10000000000), ⟨(35/32), (73/64)⟩⟩, 0, 7, 5⟩
private theorem valid11 : OrdinaryEvidence p11 Degree7Ordinary.domain := extract 11 p11 rfl

private def p12 : TraceProfile := ⟨⟨11, 7, (31611/65536), (16553/65536), (21685/65536), (36553777/10000000000), ⟨(9/8), (75/64)⟩⟩, 0, 7, 5⟩
private theorem valid12 : OrdinaryEvidence p12 Degree7Ordinary.domain := extract 12 p12 rfl

private def p13 : TraceProfile := ⟨⟨11, 7, (2559/8192), (2821/8192), (91/256), (-325904832/10000000000), ⟨(67/64), (69/64)⟩⟩, 0, 7, 5⟩
private theorem valid13 : OrdinaryEvidence p13 Degree7Ordinary.domain := extract 13 p13 rfl

private def p15 : TraceProfile := ⟨⟨11, 7, (20773/65536), (11273/32768), (22995/65536), (-220262962/10000000000), ⟨(17/16), (35/32)⟩⟩, 0, 7, 5⟩
private theorem valid15 : OrdinaryEvidence p15 Degree7Ordinary.domain := extract 15 p15 rfl

private def p17 : TraceProfile := ⟨⟨11, 7, (9935/32768), (22599/65536), (23907/65536), (-538867783/10000000000), ⟨(65/64), (67/64)⟩⟩, 0, 7, 5⟩
private theorem valid17 : OrdinaryEvidence p17 Degree7Ordinary.domain := extract 17 p17 rfl

private def p19 : TraceProfile := ⟨⟨11, 7, (20171/65536), (11293/32768), (1475/4096), (-432129911/10000000000), ⟨(33/32), (17/16)⟩⟩, 0, 7, 5⟩
private theorem valid19 : OrdinaryEvidence p19 Degree7Ordinary.domain := extract 19 p19 rfl

private def p21 : TraceProfile := ⟨⟨11, 7, (10763/32768), (2809/8192), (11129/32768), (147568498/10000000000), ⟨(35/32), (73/64)⟩⟩, 0, 7, 5⟩
private theorem valid21 : OrdinaryEvidence p21 Degree7Ordinary.domain := extract 21 p21 rfl

private def p22 : TraceProfile := ⟨⟨11, 7, (16343/32768), (4117/16384), (5247/16384), (228022060/10000000000), ⟨(75/64), (77/64)⟩⟩, 0, 7, 5⟩
private theorem valid22 : OrdinaryEvidence p22 Degree7Ordinary.domain := extract 22 p22 rfl

private def p24 : TraceProfile := ⟨⟨11, 7, (8279/16384), (8215/32768), (20715/65536), (324763155/10000000000), ⟨(19/16), (39/32)⟩⟩, 0, 7, 5⟩
private theorem valid24 : OrdinaryEvidence p24 Degree7Ordinary.domain := extract 24 p24 rfl

private def p26 : TraceProfile := ⟨⟨11, 7, (16773/32768), (8195/32768), (10223/32768), (420914219/10000000000), ⟨(77/64), (79/64)⟩⟩, 0, 7, 5⟩
private theorem valid26 : OrdinaryEvidence p26 Degree7Ordinary.domain := extract 26 p26 rfl

private def p28 : TraceProfile := ⟨⟨11, 7, (4247/8192), (4087/16384), (20181/65536), (516480925/10000000000), ⟨(39/32), (5/4)⟩⟩, 0, 7, 5⟩
private theorem valid28 : OrdinaryEvidence p28 Degree7Ordinary.domain := extract 28 p28 rfl

private def p32 : TraceProfile := ⟨⟨11, 7, (21375/65536), (22489/65536), (5601/16384), (-8327794/10000000000), ⟨(35/32), (9/8)⟩⟩, 0, 7, 5⟩
private theorem valid32 : OrdinaryEvidence p32 Degree7Ordinary.domain := extract 32 p32 rfl

private def p34 : TraceProfile := ⟨⟨11, 7, (5419/16384), (11227/32768), (11057/32768), (109169910/10000000000), ⟨(71/64), (73/64)⟩⟩, 0, 7, 5⟩
private theorem valid34 : OrdinaryEvidence p34 Degree7Ordinary.domain := extract 34 p34 rfl

private def p36 : TraceProfile := ⟨⟨11, 7, (21977/65536), (1401/4096), (21827/65536), (227321845/10000000000), ⟨(9/8), (37/32)⟩⟩, 0, 7, 5⟩
private theorem valid36 : OrdinaryEvidence p36 Degree7Ordinary.domain := extract 36 p36 rfl

private def p38 : TraceProfile := ⟨⟨11, 7, (11139/32768), (11187/32768), (21543/65536), (345562693/10000000000), ⟨(73/64), (75/64)⟩⟩, 0, 7, 5⟩
private theorem valid38 : OrdinaryEvidence p38 Degree7Ordinary.domain := extract 38 p38 rfl

private def p43 : TraceProfile := ⟨⟨11, 7, (15913/32768), (16537/65536), (21543/65536), (33114853/10000000000), ⟨(73/64), (75/64)⟩⟩, 0, 7, 5⟩
private theorem valid43 : OrdinaryEvidence p43 Degree7Ordinary.domain := extract 43 p43 rfl

private def p48 : TraceProfile := ⟨⟨11, 7, (11365/32768), (22305/65536), (21125/65536), (427137843/10000000000), ⟨(75/64), (19/16)⟩⟩, 0, 7, 5⟩
private theorem valid48 : OrdinaryEvidence p48 Degree7Ordinary.domain := extract 48 p48 rfl

private def p50 : TraceProfile := ⟨⟨11, 7, (23031/65536), (22255/65536), (20851/65536), (544777401/10000000000), ⟨(19/16), (77/64)⟩⟩, 0, 7, 5⟩
private theorem valid50 : OrdinaryEvidence p50 Degree7Ordinary.domain := extract 50 p50 rfl

private def p52 : TraceProfile := ⟨⟨11, 7, (33761/65536), (16369/65536), (20313/65536), (418048598/10000000000), ⟨(39/32), (79/64)⟩⟩, 0, 7, 5⟩
private theorem valid52 : OrdinaryEvidence p52 Degree7Ordinary.domain := extract 52 p52 rfl

private def p54 : TraceProfile := ⟨⟨11, 7, (34191/65536), (8163/32768), (20049/65536), (513971977/10000000000), ⟨(79/64), (5/4)⟩⟩, 0, 7, 5⟩
private theorem valid54 : OrdinaryEvidence p54 Degree7Ordinary.domain := extract 54 p54 rfl

private def p56 : TraceProfile := ⟨⟨11, 7, (4393/8192), (20439/65536), (23765/65536), (-696783117/10000000000), ⟨(155/128), (157/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid56 : OrdinaryEvidence p56 Degree7Ordinary.domain := extract 56 p56 rfl

private def p57 : TraceProfile := ⟨⟨11, 7, (17797/32768), (20387/65536), (23467/65536), (-589999764/10000000000), ⟨(157/128), (159/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid57 : OrdinaryEvidence p57 Degree7Ordinary.domain := extract 57 p57 rfl

private def p58 : TraceProfile := ⟨⟨11, 7, (8955/16384), (2545/8192), (2915/8192), (-537015315/10000000000), ⟨(79/64), (5/4)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid58 : OrdinaryEvidence p58 Degree7Ordinary.domain := extract 58 p58 rfl

private def p59 : TraceProfile := ⟨⟨11, 7, (1383/4096), (22395/65536), (21685/65536), (381803653/10000000000), ⟨(9/8), (75/64)⟩⟩, 0, 7, 5⟩
private theorem valid59 : OrdinaryEvidence p59 Degree7Ordinary.domain := extract 59 p59 rfl

private def p60 : TraceProfile := ⟨⟨11, 7, (35369/65536), (20413/65536), (369/1024), (-643292662/10000000000), ⟨(39/32), (79/64)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid60 : OrdinaryEvidence p60 Degree7Ordinary.domain := extract 60 p60 rfl

private def p61 : TraceProfile := ⟨⟨11, 7, (13999/65536), (21503/65536), (7613/16384), (-2629388197/10000000000), ⟨(45/64), (3/4)⟩⟩, 0, 7, 5⟩
private theorem valid61 : OrdinaryEvidence p61 Degree7Ordinary.domain := extract 61 p61 rfl

private def p62 : TraceProfile := ⟨⟨11, 7, (14601/65536), (2721/8192), (29747/65536), (-2405978612/10000000000), ⟨(47/64), (25/32)⟩⟩, 0, 7, 5⟩
private theorem valid62 : OrdinaryEvidence p62 Degree7Ordinary.domain := extract 62 p62 rfl

private def p63 : TraceProfile := ⟨⟨11, 7, (8505/32768), (22435/65536), (3373/8192), (-1514029843/10000000000), ⟨(55/64), (29/32)⟩⟩, 0, 7, 5⟩
private theorem valid63 : OrdinaryEvidence p63 Degree7Ordinary.domain := extract 63 p63 rfl

private def p64 : TraceProfile := ⟨⟨11, 7, (3145/8192), (4161/16384), (26315/65536), (-1480484817/10000000000), ⟨(57/64), (15/16)⟩⟩, 0, 7, 5⟩
private theorem valid64 : OrdinaryEvidence p64 Degree7Ordinary.domain := extract 64 p64 rfl

private def p65 : TraceProfile := ⟨⟨11, 7, (6075/16384), (16583/65536), (3373/8192), (-1688884208/10000000000), ⟨(55/64), (29/32)⟩⟩, 0, 7, 5⟩
private theorem valid65 : OrdinaryEvidence p65 Degree7Ordinary.domain := extract 65 p65 rfl

private def p66 : TraceProfile := ⟨⟨11, 7, (4403/16384), (22519/65536), (26315/65536), (-1293647748/10000000000), ⟨(57/64), (15/16)⟩⟩, 0, 7, 5⟩
private theorem valid66 : OrdinaryEvidence p66 Degree7Ordinary.domain := extract 66 p66 rfl

private def p67 : TraceProfile := ⟨⟨11, 7, (969/4096), (11043/32768), (28697/65536), (-2070376245/10000000000), ⟨(25/32), (53/64)⟩⟩, 0, 7, 5⟩
private theorem valid67 : OrdinaryEvidence p67 Degree7Ordinary.domain := extract 67 p67 rfl

private def p68 : TraceProfile := ⟨⟨11, 7, (23009/65536), (16447/65536), (14003/32768), (-2002842413/10000000000), ⟨(13/16), (55/64)⟩⟩, 0, 7, 5⟩
private theorem valid68 : OrdinaryEvidence p68 Degree7Ordinary.domain := extract 68 p68 rfl

private def p69 : TraceProfile := ⟨⟨11, 7, (8053/32768), (5563/16384), (14003/32768), (-1847243382/10000000000), ⟨(13/16), (55/64)⟩⟩, 0, 7, 5⟩
private theorem valid69 : OrdinaryEvidence p69 Degree7Ordinary.domain := extract 69 p69 rfl

private def p70 : TraceProfile := ⟨⟨11, 7, (17461/65536), (22501/65536), (26481/65536), (-1410614218/10000000000), ⟨(57/64), (59/64)⟩⟩, 0, 7, 5⟩
private theorem valid70 : OrdinaryEvidence p70 Degree7Ordinary.domain := extract 70 p70 rfl

private def p72 : TraceProfile := ⟨⟨11, 7, (8881/32768), (22535/65536), (26149/65536), (-1300188016/10000000000), ⟨(29/32), (15/16)⟩⟩, 0, 7, 5⟩
private theorem valid72 : OrdinaryEvidence p72 Degree7Ordinary.domain := extract 72 p72 rfl

private def p74 : TraceProfile := ⟨⟨11, 7, (16859/65536), (11205/32768), (27153/65536), (-1632582804/10000000000), ⟨(55/64), (57/64)⟩⟩, 0, 7, 5⟩
private theorem valid74 : OrdinaryEvidence p74 Degree7Ordinary.domain := extract 74 p74 rfl

private def p76 : TraceProfile := ⟨⟨11, 7, (2145/8192), (22459/65536), (26815/65536), (-1521337976/10000000000), ⟨(7/8), (29/32)⟩⟩, 0, 7, 5⟩
private theorem valid76 : OrdinaryEvidence p76 Degree7Ordinary.domain := extract 76 p76 rfl

private def p78 : TraceProfile := ⟨⟨11, 7, (6247/32768), (20643/65536), (32221/65536), (-3184653142/10000000000), ⟨(5/8), (43/64)⟩⟩, 0, 7, 5⟩
private theorem valid78 : OrdinaryEvidence p78 Degree7Ordinary.domain := extract 78 p78 rfl

private def p79 : TraceProfile := ⟨⟨11, 7, (1637/8192), (21023/65536), (15757/32768), (-2963754008/10000000000), ⟨(21/32), (45/64)⟩⟩, 0, 7, 5⟩
private theorem valid79 : OrdinaryEvidence p79 Degree7Ordinary.domain := extract 79 p79 rfl

private def p86 : TraceProfile := ⟨⟨11, 7, (4591/16384), (2823/8192), (25493/65536), (-1080547907/10000000000), ⟨(15/16), (31/32)⟩⟩, 0, 7, 5⟩
private theorem valid86 : OrdinaryEvidence p86 Degree7Ordinary.domain := extract 86 p86 rfl

private def p88 : TraceProfile := ⟨⟨11, 7, (18665/65536), (22599/65536), (12585/32768), (-971237299/10000000000), ⟨(61/64), (63/64)⟩⟩, 0, 7, 5⟩
private theorem valid88 : OrdinaryEvidence p88 Degree7Ordinary.domain := extract 88 p88 rfl

private def p90 : TraceProfile := ⟨⟨11, 7, (18967/65536), (22607/65536), (24849/65536), (-862381569/10000000000), ⟨(31/32), 1⟩⟩, 0, 7, 5⟩
private theorem valid90 : OrdinaryEvidence p90 Degree7Ordinary.domain := extract 90 p90 rfl

private def p92 : TraceProfile := ⟨⟨11, 7, (4817/16384), (11305/32768), (6133/16384), (-754051008/10000000000), ⟨(63/64), (65/64)⟩⟩, 0, 7, 5⟩
private theorem valid92 : OrdinaryEvidence p92 Degree7Ordinary.domain := extract 92 p92 rfl

private def p105 : TraceProfile := ⟨⟨11, 7, (5005/16384), (22593/65536), (23753/65536), (-543732194/10000000000), ⟨(33/32), (67/64)⟩⟩, 0, 7, 5⟩
private theorem valid105 : OrdinaryEvidence p105 Degree7Ordinary.domain := extract 105 p105 rfl

private def p107 : TraceProfile := ⟨⟨11, 7, (10311/32768), (11279/32768), (23145/65536), (-330335984/10000000000), ⟨(17/16), (69/64)⟩⟩, 0, 7, 5⟩
private theorem valid107 : OrdinaryEvidence p107 Degree7Ordinary.domain := extract 107 p107 rfl

private def p109 : TraceProfile := ⟨⟨11, 7, (20923/65536), (22533/65536), (11423/32768), (-224427739/10000000000), ⟨(69/64), (35/32)⟩⟩, 0, 7, 5⟩
private theorem valid109 : OrdinaryEvidence p109 Degree7Ordinary.domain := extract 109 p109 rfl

private def p111 : TraceProfile := ⟨⟨11, 7, (19719/65536), (5651/16384), (12031/32768), (-651328801/10000000000), ⟨(65/64), (33/32)⟩⟩, 0, 7, 5⟩
private theorem valid111 : OrdinaryEvidence p111 Degree7Ordinary.domain := extract 111 p111 rfl

private def p113 : TraceProfile := ⟨⟨11, 7, (31089/65536), (4019/16384), (21381/65536), (-748373539/10000000000), ⟨(137/128), (139/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid113 : OrdinaryEvidence p113 Degree7Ordinary.domain := extract 113 p113 rfl

private def p114 : TraceProfile := ⟨⟨11, 7, (1399/4096), (4019/16384), (21381/65536), (-290189122/10000000000), ⟨(137/128), (139/128)⟩⟩, (4447/16384), 7, 5⟩
private theorem valid114 : OrdinaryEvidence p114 Degree7Ordinary.domain := extract 114 p114 rfl

private def p115 : TraceProfile := ⟨⟨11, 7, (15319/32768), (4023/16384), (21649/65536), (-822210069/10000000000), ⟨(135/128), (137/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid115 : OrdinaryEvidence p115 Degree7Ordinary.domain := extract 115 p115 rfl

private def p116 : TraceProfile := ⟨⟨11, 7, (30863/65536), (16085/65536), (10757/32768), (-784173908/10000000000), ⟨(17/16), (69/64)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid116 : OrdinaryEvidence p116 Degree7Ordinary.domain := extract 116 p116 rfl

private def p117 : TraceProfile := ⟨⟨11, 7, (15657/32768), (16067/65536), (83/256), (-698913795/10000000000), ⟨(69/64), (35/32)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid117 : OrdinaryEvidence p117 Degree7Ordinary.domain := extract 117 p117 rfl

private def p119 : TraceProfile := ⟨⟨11, 7, (9709/32768), (22609/65536), (24375/65536), (-759442773/10000000000), ⟨1, (65/64)⟩⟩, 0, 7, 5⟩
private theorem valid119 : OrdinaryEvidence p119 Degree7Ordinary.domain := extract 119 p119 rfl

private def p121 : TraceProfile := ⟨⟨11, 7, (18515/65536), (353/1024), (25331/65536), (-1086549697/10000000000), ⟨(61/64), (31/32)⟩⟩, 0, 7, 5⟩
private theorem valid121 : OrdinaryEvidence p121 Degree7Ordinary.domain := extract 121 p121 rfl

private def p123 : TraceProfile := ⟨⟨11, 7, (19117/65536), (22609/65536), (12345/32768), (-868053587/10000000000), ⟨(63/64), 1⟩⟩, 0, 7, 5⟩
private theorem valid123 : OrdinaryEvidence p123 Degree7Ordinary.domain := extract 123 p123 rfl

private def p125 : TraceProfile := ⟨⟨11, 7, (7547/16384), (16105/65536), (685/2048), (-894911928/10000000000), ⟨(133/128), (135/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid125 : OrdinaryEvidence p125 Degree7Ordinary.domain := extract 125 p125 rfl

private def p126 : TraceProfile := ⟨⟨11, 7, (11273/32768), (16067/65536), (83/256), (-232877869/10000000000), ⟨(69/64), (35/32)⟩⟩, (4447/16384), 7, 5⟩
private theorem valid126 : OrdinaryEvidence p126 Degree7Ordinary.domain := extract 126 p126 rfl

private def p127 : TraceProfile := ⟨⟨11, 7, (36279/65536), (8057/32768), (13809/32768), (-2133849305/10000000000), ⟨(131/128), (133/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid127 : OrdinaryEvidence p127 Degree7Ordinary.domain := extract 127 p127 rfl

private def p128 : TraceProfile := ⟨⟨11, 7, (22429/65536), (1397/4096), (21403/65536), (309032256/10000000000), ⟨(37/32), (75/64)⟩⟩, 0, 7, 5⟩
private theorem valid128 : OrdinaryEvidence p128 Degree7Ordinary.domain := extract 128 p128 rfl

private def p130 : TraceProfile := ⟨⟨11, 7, (1383/4096), (22395/65536), (21685/65536), (193040917/10000000000), ⟨(73/64), (37/32)⟩⟩, 0, 7, 5⟩
private theorem valid130 : OrdinaryEvidence p130 Degree7Ordinary.domain := extract 130 p130 rfl

private def p132 : TraceProfile := ⟨⟨11, 7, (10763/32768), (2809/8192), (11129/32768), (-14552615/10000000000), ⟨(71/64), (9/8)⟩⟩, 0, 7, 5⟩
private theorem valid132 : OrdinaryEvidence p132 Degree7Ordinary.domain := extract 132 p132 rfl

private def p134 : TraceProfile := ⟨⟨11, 7, (2653/8192), (22505/65536), (11275/32768), (-119175967/10000000000), ⟨(35/32), (71/64)⟩⟩, 0, 7, 5⟩
private theorem valid134 : OrdinaryEvidence p134 Degree7Ordinary.domain := extract 134 p134 rfl

private def p136 : TraceProfile := ⟨⟨11, 7, (32891/65536), (20661/65536), (6327/16384), (-1242479232/10000000000), ⟨(145/128), (147/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid136 : OrdinaryEvidence p136 Degree7Ordinary.domain := extract 136 p136 rfl

private def p137 : TraceProfile := ⟨⟨11, 7, (33341/65536), (20623/65536), (781/2048), (-1131734318/10000000000), ⟨(147/128), (149/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid137 : OrdinaryEvidence p137 Degree7Ordinary.domain := extract 137 p137 rfl

private def p138 : TraceProfile := ⟨⟨11, 7, (4055/8192), (20697/65536), (25627/65536), (-1354018179/10000000000), ⟨(143/128), (145/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid138 : OrdinaryEvidence p138 Degree7Ordinary.domain := extract 138 p138 rfl

private def p139 : TraceProfile := ⟨⟨11, 7, (33567/65536), (10301/32768), (24835/65536), (-1076646725/10000000000), ⟨(37/32), (75/64)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid139 : OrdinaryEvidence p139 Degree7Ordinary.domain := extract 139 p139 rfl

private def p140 : TraceProfile := ⟨⟨11, 7, (8279/16384), (10321/32768), (25149/65536), (-1186934763/10000000000), ⟨(73/64), (37/32)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid140 : OrdinaryEvidence p140 Degree7Ordinary.domain := extract 140 p140 rfl

private def p142 : TraceProfile := ⟨⟨11, 7, (34693/65536), (20489/65536), (12033/32768), (-804280764/10000000000), ⟨(153/128), (155/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid142 : OrdinaryEvidence p142 Degree7Ordinary.domain := extract 142 p142 rfl

private def p143 : TraceProfile := ⟨⟨11, 7, (34243/65536), (2567/8192), (24371/65536), (-912642937/10000000000), ⟨(151/128), (153/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid143 : OrdinaryEvidence p143 Degree7Ordinary.domain := extract 143 p143 rfl

private def p144 : TraceProfile := ⟨⟨11, 7, (34017/65536), (20559/65536), (24525/65536), (-967096811/10000000000), ⟨(75/64), (19/16)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid144 : OrdinaryEvidence p144 Degree7Ordinary.domain := extract 144 p144 rfl

private def p145 : TraceProfile := ⟨⟨11, 7, (8617/16384), (20513/65536), (12109/32768), (-858374864/10000000000), ⟨(19/16), (77/64)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid145 : OrdinaryEvidence p145 Degree7Ordinary.domain := extract 145 p145 rfl

private def p148 : TraceProfile := ⟨⟨11, 7, (15995/32768), (20729/65536), (12975/32768), (-1464851878/10000000000), ⟨(141/128), (143/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid148 : OrdinaryEvidence p148 Degree7Ordinary.domain := extract 148 p148 rfl

private def p151 : TraceProfile := ⟨⟨11, 7, (7941/16384), (20743/65536), (26113/65536), (-1498805539/10000000000), ⟨(35/32), (71/64)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid151 : OrdinaryEvidence p151 Degree7Ordinary.domain := extract 151 p151 rfl

private def p152 : TraceProfile := ⟨⟨11, 7, (32215/65536), (20713/65536), (6447/16384), (-1410073355/10000000000), ⟨(71/64), (9/8)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid152 : OrdinaryEvidence p152 Degree7Ordinary.domain := extract 152 p152 rfl

private def p164 : TraceProfile := ⟨⟨11, 7, (4041/8192), (20705/65536), (25707/65536), (-1454590416/10000000000), ⟨(143/128), (9/8)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid164 : OrdinaryEvidence p164 Degree7Ordinary.domain := extract 164 p164 rfl

private def p165 : TraceProfile := ⟨⟨11, 7, (2869/8192), (16041/65536), (10459/32768), (-165996084/10000000000), ⟨(141/128), (71/64)⟩⟩, (4447/16384), 7, 5⟩
private theorem valid165 : OrdinaryEvidence p165 Degree7Ordinary.domain := extract 165 p165 rfl

private def p168 : TraceProfile := ⟨⟨11, 7, (32553/65536), (1293/4096), (25547/65536), (-1421129727/10000000000), ⟨(9/8), (145/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid168 : OrdinaryEvidence p168 Degree7Ordinary.domain := extract 168 p168 rfl

private def p169 : TraceProfile := ⟨⟨11, 7, (8251/16384), (5163/16384), (6307/16384), (-1313937756/10000000000), ⟨(73/64), (147/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid169 : OrdinaryEvidence p169 Degree7Ordinary.domain := extract 169 p169 rfl

private def p170 : TraceProfile := ⟨⟨11, 7, (16389/32768), (10335/32768), (25387/65536), (-1369464735/10000000000), ⟨(145/128), (73/64)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid170 : OrdinaryEvidence p170 Degree7Ordinary.domain := extract 170 p170 rfl

private def p171 : TraceProfile := ⟨⟨11, 7, (16727/32768), (20613/65536), (24913/65536), (-1203261081/10000000000), ⟨(37/32), (149/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid171 : OrdinaryEvidence p171 Degree7Ordinary.domain := extract 171 p171 rfl

private def p172 : TraceProfile := ⟨⟨11, 7, (33905/65536), (10285/32768), (12301/32768), (-1093386528/10000000000), ⟨(75/64), (151/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid172 : OrdinaryEvidence p172 Degree7Ordinary.domain := extract 172 p172 rfl

private def p235 : TraceProfile := ⟨⟨11, 7, (45383/65536), (15843/65536), (9409/65536), (6864549217/10000000000), ⟨(155/64), (79/32)⟩⟩, 0, 7, 5⟩
private theorem valid235 : OrdinaryEvidence p235 Degree7Ordinary.domain := extract 235 p235 rfl

private def p236 : TraceProfile := ⟨⟨11, 7, (45383/65536), (15699/65536), (4609/32768), (7014580016/10000000000), ⟨(157/64), (5/2)⟩⟩, 0, 7, 5⟩
private theorem valid236 : OrdinaryEvidence p236 Degree7Ordinary.domain := extract 236 p236 rfl

private def p237 : TraceProfile := ⟨⟨11, 7, (45383/65536), (8105/32768), (9913/65536), (6480435968/10000000000), ⟨(75/32), (153/64)⟩⟩, 0, 7, 5⟩
private theorem valid237 : OrdinaryEvidence p237 Degree7Ordinary.domain := extract 237 p237 rfl

private def p238 : TraceProfile := ⟨⟨11, 7, (45383/65536), (8031/32768), (9707/65536), (6635655039/10000000000), ⟨(19/8), (155/64)⟩⟩, 0, 7, 5⟩
private theorem valid238 : OrdinaryEvidence p238 Degree7Ordinary.domain := extract 238 p238 rfl

private def p239 : TraceProfile := ⟨⟨11, 7, (41503/65536), (15395/65536), (16093/65536), (2147706713/10000000000), ⟨(95/64), (49/32)⟩⟩, 0, 7, 5⟩
private theorem valid239 : OrdinaryEvidence p239 Degree7Ordinary.domain := extract 239 p239 rfl

private def p240 : TraceProfile := ⟨⟨11, 7, (42363/65536), (7635/32768), (7845/32768), (2330973783/10000000000), ⟨(97/64), (25/16)⟩⟩, 0, 7, 5⟩
private theorem valid240 : OrdinaryEvidence p240 Degree7Ordinary.domain := extract 240 p240 rfl

private def p241 : TraceProfile := ⟨⟨11, 7, (4919/8192), (7849/32768), (17157/65536), (1712836300/10000000000), ⟨(45/32), (93/64)⟩⟩, 0, 7, 5⟩
private theorem valid241 : OrdinaryEvidence p241 Degree7Ordinary.domain := extract 241 p241 rfl

private def p242 : TraceProfile := ⟨⟨11, 7, (10053/16384), (15579/65536), (8361/32768), (1888279121/10000000000), ⟨(23/16), (95/64)⟩⟩, 0, 7, 5⟩
private theorem valid242 : OrdinaryEvidence p242 Degree7Ordinary.domain := extract 242 p242 rfl

private def p243 : TraceProfile := ⟨⟨11, 7, (11451/16384), (3689/16384), (8303/32768), (2753769676/10000000000), ⟨(105/64), (27/16)⟩⟩, 0, 7, 5⟩
private theorem valid243 : OrdinaryEvidence p243 Degree7Ordinary.domain := extract 243 p243 rfl

private def p244 : TraceProfile := ⟨⟨11, 7, (5833/8192), (7313/32768), (16201/65536), (2915989387/10000000000), ⟨(107/64), (55/32)⟩⟩, 0, 7, 5⟩
private theorem valid244 : OrdinaryEvidence p244 Degree7Ordinary.domain := extract 244 p244 rfl

private def p245 : TraceProfile := ⟨⟨11, 7, (43653/65536), (15079/65536), (15107/65536), (2664116081/10000000000), ⟨(25/16), (103/64)⟩⟩, 0, 7, 5⟩
private theorem valid245 : OrdinaryEvidence p245 Degree7Ordinary.domain := extract 245 p245 rfl

private def p246 : TraceProfile := ⟨⟨11, 7, (44513/65536), (14951/65536), (8619/32768), (2506136639/10000000000), ⟨(51/32), (105/64)⟩⟩, 0, 7, 5⟩
private theorem valid246 : OrdinaryEvidence p246 Degree7Ordinary.domain := extract 246 p246 rfl

private def p247 : TraceProfile := ⟨⟨11, 7, (23977/32768), (7215/32768), (61/256), (3155810434/10000000000), ⟨(55/32), (113/64)⟩⟩, 0, 7, 5⟩
private theorem valid247 : OrdinaryEvidence p247 Degree7Ordinary.domain := extract 247 p247 rfl

private def p248 : TraceProfile := ⟨⟨11, 7, (24407/32768), (3575/16384), (15241/65536), (3312886904/10000000000), ⟨(7/4), (115/64)⟩⟩, 0, 7, 5⟩
private theorem valid248 : OrdinaryEvidence p248 Degree7Ordinary.domain := extract 248 p248 rfl

private def p249 : TraceProfile := ⟨⟨11, 7, (6263/8192), (14105/65536), (14699/65536), (3545232117/10000000000), ⟨(115/64), (59/32)⟩⟩, 0, 7, 5⟩
private theorem valid249 : OrdinaryEvidence p249 Degree7Ordinary.domain := extract 249 p249 rfl

private def p250 : TraceProfile := ⟨⟨11, 7, (12741/16384), (13975/65536), (897/4096), (3697552654/10000000000), ⟨(117/64), (15/8)⟩⟩, 0, 7, 5⟩
private theorem valid250 : OrdinaryEvidence p250 Degree7Ordinary.domain := extract 250 p250 rfl

private def p251 : TraceProfile := ⟨⟨11, 7, (35073/65536), (19083/65536), (14699/65536), (4024398932/10000000000), ⟨(115/64), (59/32)⟩⟩, 0, 7, 5⟩
private theorem valid251 : OrdinaryEvidence p251 Degree7Ordinary.domain := extract 251 p251 rfl

private def p252 : TraceProfile := ⟨⟨11, 7, (35675/65536), (18907/65536), (897/4096), (4179393019/10000000000), ⟨(117/64), (15/8)⟩⟩, 0, 7, 5⟩
private theorem valid252 : OrdinaryEvidence p252 Degree7Ordinary.domain := extract 252 p252 rfl

private def p254 : TraceProfile := ⟨⟨11, 7, (74673/65536), (10823/32768), (13945/65536), (1488301296/10000000000), ⟨(115/64), (233/128)⟩⟩, 0, 7, 5⟩
private theorem valid254 : OrdinaryEvidence p254 Degree7Ordinary.domain := extract 254 p254 rfl

private def p257 : TraceProfile := ⟨⟨11, 7, (37659/32768), (21547/65536), (13779/65536), (1561924259/10000000000), ⟨(29/16), (235/128)⟩⟩, 0, 7, 5⟩
private theorem valid257 : OrdinaryEvidence p257 Degree7Ordinary.domain := extract 257 p257 rfl

private def p260 : TraceProfile := ⟨⟨11, 7, (76285/65536), (10699/32768), (6767/32768), (1671749163/10000000000), ⟨(235/128), (119/64)⟩⟩, 0, 7, 5⟩
private theorem valid260 : OrdinaryEvidence p260 Degree7Ordinary.domain := extract 260 p260 rfl

private def p263 : TraceProfile := ⟨⟨11, 7, (76931/65536), (21299/65536), (6687/32768), (1744277499/10000000000), ⟨(237/128), (15/8)⟩⟩, 0, 7, 5⟩
private theorem valid263 : OrdinaryEvidence p263 Degree7Ordinary.domain := extract 263 p263 rfl

private def p267 : TraceProfile := ⟨⟨11, 7, (52255/65536), (6891/32768), (13851/65536), (3922547678/10000000000), ⟨(15/8), (123/64)⟩⟩, 0, 7, 5⟩
private theorem valid267 : OrdinaryEvidence p267 Degree7Ordinary.domain := extract 267 p267 rfl

private def p268 : TraceProfile := ⟨⟨11, 7, (53115/65536), (6827/32768), (13529/65536), (4070356934/10000000000), ⟨(61/32), (125/64)⟩⟩, 0, 7, 5⟩
private theorem valid268 : OrdinaryEvidence p268 Degree7Ordinary.domain := extract 268 p268 rfl

private def p269 : TraceProfile := ⟨⟨11, 7, (54405/65536), (1683/8192), (13065/65536), (4288460279/10000000000), ⟨(125/64), 2⟩⟩, 0, 7, 5⟩
private theorem valid269 : OrdinaryEvidence p269 Degree7Ordinary.domain := extract 269 p269 rfl

private def p270 : TraceProfile := ⟨⟨11, 7, (55265/65536), (6669/32768), (12767/65536), (4431938773/10000000000), ⟨(127/64), (65/32)⟩⟩, 0, 7, 5⟩
private theorem valid270 : OrdinaryEvidence p270 Degree7Ordinary.domain := extract 270 p270 rfl

private def p271 : TraceProfile := ⟨⟨11, 7, (14139/16384), (411/2048), (12337/65536), (4643553982/10000000000), ⟨(65/32), (133/64)⟩⟩, 0, 7, 5⟩
private theorem valid271 : OrdinaryEvidence p271 Degree7Ordinary.domain := extract 271 p271 rfl

private def p272 : TraceProfile := ⟨⟨11, 7, (7177/8192), (13029/65536), (12061/65536), (4782613779/10000000000), ⟨(33/16), (135/64)⟩⟩, 0, 7, 5⟩
private theorem valid272 : OrdinaryEvidence p272 Degree7Ordinary.domain := extract 272 p272 rfl

private def p274 : TraceProfile := ⟨⟨11, 7, (1303/2048), (17219/65536), (11405/65536), (5622209648/10000000000), ⟨(137/64), (35/16)⟩⟩, 0, 7, 5⟩
private theorem valid274 : OrdinaryEvidence p274 Degree7Ordinary.domain := extract 274 p274 rfl

private def p275 : TraceProfile := ⟨⟨11, 7, (20547/32768), (17381/65536), (5831/32768), (5485987743/10000000000), ⟨(135/64), (69/32)⟩⟩, 0, 7, 5⟩
private theorem valid275 : OrdinaryEvidence p275 Degree7Ordinary.domain := extract 275 p275 rfl

private def p276 : TraceProfile := ⟨⟨11, 7, (9521/16384), (2277/8192), (13065/65536), (4778713089/10000000000), ⟨(125/64), 2⟩⟩, 0, 7, 5⟩
private theorem valid276 : OrdinaryEvidence p276 Degree7Ordinary.domain := extract 276 p276 rfl

private def p277 : TraceProfile := ⟨⟨11, 7, (19343/32768), (9023/32768), (12767/65536), (4923814383/10000000000), ⟨(127/64), (65/32)⟩⟩, 0, 7, 5⟩
private theorem valid277 : OrdinaryEvidence p277 Degree7Ordinary.domain := extract 277 p277 rfl

private def p278 : TraceProfile := ⟨⟨11, 7, (18289/32768), (9323/32768), (13851/65536), (4407842278/10000000000), ⟨(15/8), (123/64)⟩⟩, 0, 7, 5⟩
private theorem valid278 : OrdinaryEvidence p278 Degree7Ordinary.domain := extract 278 p278 rfl

private def p279 : TraceProfile := ⟨⟨11, 7, (9295/16384), (18473/65536), (13529/65536), (4557626240/10000000000), ⟨(61/32), (125/64)⟩⟩, 0, 7, 5⟩
private theorem valid279 : OrdinaryEvidence p279 Degree7Ordinary.domain := extract 279 p279 rfl

private def p281 : TraceProfile := ⟨⟨11, 7, (38949/32768), (661/2048), (6569/32768), (1852317638/10000000000), ⟨(15/8), (243/128)⟩⟩, 0, 7, 5⟩
private theorem valid281 : OrdinaryEvidence p281 Degree7Ordinary.domain := extract 281 p281 rfl

private def p284 : TraceProfile := ⟨⟨11, 7, (78543/65536), (21053/65536), (1623/8192), (1923899181/10000000000), ⟨(121/64), (245/128)⟩⟩, 0, 7, 5⟩
private theorem valid284 : OrdinaryEvidence p284 Degree7Ordinary.domain := extract 284 p284 rfl

private def p287 : TraceProfile := ⟨⟨11, 7, (79511/65536), (25731/65536), (12757/65536), (1790733837/10000000000), ⟨(245/128), (31/16)⟩⟩, 0, 7, 5⟩
private theorem valid287 : OrdinaryEvidence p287 Degree7Ordinary.domain := extract 287 p287 rfl

private def p290 : TraceProfile := ⟨⟨11, 7, (20039/16384), (25611/65536), (12609/65536), (1839821057/10000000000), ⟨(247/128), (125/64)⟩⟩, 0, 7, 5⟩
private theorem valid290 : OrdinaryEvidence p290 Degree7Ordinary.domain := extract 290 p290 rfl

private def p293 : TraceProfile := ⟨⟨11, 7, (20281/16384), (3179/8192), (12391/65536), (1914805801/10000000000), ⟨(125/64), (253/128)⟩⟩, 0, 7, 5⟩
private theorem valid293 : OrdinaryEvidence p293 Degree7Ordinary.domain := extract 293 p293 rfl

private def p296 : TraceProfile := ⟨⟨11, 7, (81769/65536), (12657/32768), (1531/8192), (1965685574/10000000000), ⟨(63/32), (255/128)⟩⟩, 0, 7, 5⟩
private theorem valid296 : OrdinaryEvidence p296 Degree7Ordinary.domain := extract 296 p296 rfl

private def p299 : TraceProfile := ⟨⟨11, 7, (82737/65536), (1571/4096), (6019/32768), (2042728903/10000000000), ⟨(255/128), (129/64)⟩⟩, 0, 7, 5⟩
private theorem valid299 : OrdinaryEvidence p299 Degree7Ordinary.domain := extract 299 p299 rfl

private def p302 : TraceProfile := ⟨⟨11, 7, (41691/32768), (25019/65536), (2975/16384), (2094930357/10000000000), ⟨(257/128), (65/32)⟩⟩, 0, 7, 5⟩
private theorem valid302 : OrdinaryEvidence p302 Degree7Ordinary.domain := extract 302 p302 rfl

private def p304 : TraceProfile := ⟨⟨11, 7, (39589/65536), (17793/65536), (12337/65536), (5137933004/10000000000), ⟨(65/32), (133/64)⟩⟩, 0, 7, 5⟩
private theorem valid304 : OrdinaryEvidence p304 Degree7Ordinary.domain := extract 304 p304 rfl

private def p305 : TraceProfile := ⟨⟨11, 7, (40191/65536), (17627/65536), (12061/65536), (5278415769/10000000000), ⟨(33/16), (135/64)⟩⟩, 0, 7, 5⟩
private theorem valid305 : OrdinaryEvidence p305 Degree7Ordinary.domain := extract 305 p305 rfl

private def p307 : TraceProfile := ⟨⟨11, 7, (84349/65536), (24843/65536), (5849/32768), (2173804779/10000000000), ⟨(65/32), (263/128)⟩⟩, 0, 7, 5⟩
private theorem valid307 : OrdinaryEvidence p307 Degree7Ordinary.domain := extract 307 p307 rfl

private def p310 : TraceProfile := ⟨⟨11, 7, (84995/65536), (24727/65536), (5783/32768), (2226816406/10000000000), ⟨(131/64), (265/128)⟩⟩, 0, 7, 5⟩
private theorem valid310 : OrdinaryEvidence p310 Degree7Ordinary.domain := extract 310 p310 rfl

private def p313 : TraceProfile := ⟨⟨11, 7, (42981/32768), (12277/32768), (11371/65536), (2326033957/10000000000), ⟨(265/128), (67/32)⟩⟩, 0, 7, 5⟩
private theorem valid313 : OrdinaryEvidence p313 Degree7Ordinary.domain := extract 313 p313 rfl

private def p316 : TraceProfile := ⟨⟨11, 7, (86607/65536), (24439/65536), (2811/16384), (2394657698/10000000000), ⟨(267/128), (135/64)⟩⟩, 0, 7, 5⟩
private theorem valid316 : OrdinaryEvidence p316 Degree7Ordinary.domain := extract 316 p316 rfl

private def p319 : TraceProfile := ⟨⟨11, 7, (87575/65536), (24267/65536), (691/4096), (2498892950/10000000000), ⟨(135/64), (273/128)⟩⟩, 0, 7, 5⟩
private theorem valid319 : OrdinaryEvidence p319 Degree7Ordinary.domain := extract 319 p319 rfl

private def p322 : TraceProfile := ⟨⟨11, 7, (22055/16384), (12077/32768), (10933/65536), (2561381502/10000000000), ⟨(17/8), (275/128)⟩⟩, 0, 7, 5⟩
private theorem valid322 : OrdinaryEvidence p322 Degree7Ordinary.domain := extract 322 p322 rfl

private def p325 : TraceProfile := ⟨⟨11, 7, (22297/16384), (23985/65536), (10753/65536), (2654751808/10000000000), ⟨(275/128), (139/64)⟩⟩, 0, 7, 5⟩
private theorem valid325 : OrdinaryEvidence p325 Degree7Ordinary.domain := extract 325 p325 rfl

private def p328 : TraceProfile := ⟨⟨11, 7, (89833/65536), (23873/65536), (5317/32768), (2720889078/10000000000), ⟨(277/128), (35/16)⟩⟩, 0, 7, 5⟩
private theorem valid328 : OrdinaryEvidence p328 Degree7Ordinary.domain := extract 328 p328 rfl

private def p331 : TraceProfile := ⟨⟨11, 7, (42599/65536), (16979/65536), (11035/65536), (5823442591/10000000000), ⟨(35/16), (143/64)⟩⟩, 0, 7, 5⟩
private theorem valid331 : OrdinaryEvidence p331 Degree7Ordinary.domain := extract 331 p331 rfl

private def p332 : TraceProfile := ⟨⟨11, 7, (21601/32768), (8411/32768), (10797/65536), (5955534378/10000000000), ⟨(71/32), (145/64)⟩⟩, 0, 7, 5⟩
private theorem valid332 : OrdinaryEvidence p332 Degree7Ordinary.domain := extract 332 p332 rfl

private def p333 : TraceProfile := ⟨⟨11, 7, (44105/65536), (16589/65536), (10453/65536), (6150748091/10000000000), ⟨(145/64), (37/16)⟩⟩, 0, 7, 5⟩
private theorem valid333 : OrdinaryEvidence p333 Degree7Ordinary.domain := extract 333 p333 rfl

private def p334 : TraceProfile := ⟨⟨11, 7, (44707/65536), (4109/16384), (1279/8192), (6279075339/10000000000), ⟨(147/64), (75/32)⟩⟩, 0, 7, 5⟩
private theorem valid334 : OrdinaryEvidence p334 Degree7Ordinary.domain := extract 334 p334 rfl

private def p336 : TraceProfile := ⟨⟨11, 7, (90801/65536), (11853/32768), (2615/16384), (2820199190/10000000000), ⟨(35/16), (283/128)⟩⟩, 0, 7, 5⟩
private theorem valid336 : OrdinaryEvidence p336 Degree7Ordinary.domain := extract 336 p336 rfl

private def p339 : TraceProfile := ⟨⟨11, 7, (45723/32768), (5899/16384), (10347/65536), (2886767955/10000000000), ⟨(141/64), (285/128)⟩⟩, 0, 7, 5⟩
private theorem valid339 : OrdinaryEvidence p339 Degree7Ordinary.domain := extract 339 p339 rfl

private def p342 : TraceProfile := ⟨⟨11, 7, (92413/65536), (23431/65536), (10179/65536), (2977259075/10000000000), ⟨(285/128), (9/4)⟩⟩, 0, 7, 5⟩
private theorem valid342 : OrdinaryEvidence p342 Degree7Ordinary.domain := extract 342 p342 rfl

private def p345 : TraceProfile := ⟨⟨11, 7, (93059/65536), (23323/65536), (10069/65536), (3037445833/10000000000), ⟨(287/128), (145/64)⟩⟩, 0, 7, 5⟩
private theorem valid345 : OrdinaryEvidence p345 Degree7Ordinary.domain := extract 345 p345 rfl

private def p348 : TraceProfile := ⟨⟨11, 7, (47013/32768), (23161/65536), (9907/65536), (3133082663/10000000000), ⟨(145/64), (293/128)⟩⟩, 0, 7, 5⟩
private theorem valid348 : OrdinaryEvidence p348 Degree7Ordinary.domain := extract 348 p348 rfl

private def p351 : TraceProfile := ⟨⟨11, 7, (94671/65536), (23053/65536), (4901/32768), (3197001701/10000000000), ⟨(73/32), (295/128)⟩⟩, 0, 7, 5⟩
private theorem valid351 : OrdinaryEvidence p351 Degree7Ordinary.domain := extract 351 p351 rfl

private def p354 : TraceProfile := ⟨⟨11, 7, (95639/65536), (11447/32768), (4823/32768), (3290417404/10000000000), ⟨(295/128), (149/64)⟩⟩, 0, 7, 5⟩
private theorem valid354 : OrdinaryEvidence p354 Degree7Ordinary.domain := extract 354 p354 rfl

private def p357 : TraceProfile := ⟨⟨11, 7, (24071/16384), (5697/16384), (1193/8192), (3348636652/10000000000), ⟨(297/128), (75/32)⟩⟩, 0, 7, 5⟩
private theorem valid357 : OrdinaryEvidence p357 Degree7Ordinary.domain := extract 357 p357 rfl

private def p360 : TraceProfile := ⟨⟨11, 7, (24313/16384), (22631/65536), (9393/65536), (3437326796/10000000000), ⟨(75/32), (303/128)⟩⟩, 0, 7, 5⟩
private theorem valid360 : OrdinaryEvidence p360 Degree7Ordinary.domain := extract 360 p360 rfl

private def p363 : TraceProfile := ⟨⟨11, 7, (97897/65536), (22527/65536), (9295/65536), (3498777126/10000000000), ⟨(151/64), (305/128)⟩⟩, 0, 7, 5⟩
private theorem valid363 : OrdinaryEvidence p363 Degree7Ordinary.domain := extract 363 p363 rfl

private def p366 : TraceProfile := ⟨⟨11, 7, (98865/65536), (5593/16384), (4575/32768), (3591292378/10000000000), ⟨(305/128), (77/32)⟩⟩, 0, 7, 5⟩
private theorem valid366 : OrdinaryEvidence p366 Degree7Ordinary.domain := extract 366 p366 rfl

private def p369 : TraceProfile := ⟨⟨11, 7, (49755/32768), (11135/32768), (9055/65536), (3651237348/10000000000), ⟨(307/128), (155/64)⟩⟩, 0, 7, 5⟩
private theorem valid369 : OrdinaryEvidence p369 Degree7Ordinary.domain := extract 369 p369 rfl

private def p375 : TraceProfile := ⟨⟨11, 7, (21763/32768), (15981/65536), (21413/65536), (532282727/10000000000), ⟨(85/64), (11/8)⟩⟩, 0, 7, 5⟩
private theorem valid375 : OrdinaryEvidence p375 Degree7Ordinary.domain := extract 375 p375 rfl

private def p376 : TraceProfile := ⟨⟨11, 7, (44533/65536), (15871/65536), (10433/32768), (748322243/10000000000), ⟨(87/64), (45/32)⟩⟩, 0, 7, 5⟩
private theorem valid376 : OrdinaryEvidence p376 Degree7Ordinary.domain := extract 376 p376 rfl

private def p377 : TraceProfile := ⟨⟨11, 7, (8763/16384), (16235/65536), (4883/16384), (802777407/10000000000), ⟨(5/4), (83/64)⟩⟩, 0, 7, 5⟩
private theorem valid377 : OrdinaryEvidence p377 Degree7Ordinary.domain := extract 377 p377 rfl

private def p378 : TraceProfile := ⟨⟨11, 7, (4489/8192), (8069/32768), (9515/32768), (989069074/10000000000), ⟨(41/32), (85/64)⟩⟩, 0, 7, 5⟩
private theorem valid378 : OrdinaryEvidence p378 Degree7Ordinary.domain := extract 378 p378 rfl

private def p379 : TraceProfile := ⟨⟨11, 7, (19031/32768), (15871/65536), (8917/32768), (1445293758/10000000000), ⟨(87/64), (45/32)⟩⟩, 0, 7, 5⟩
private theorem valid379 : OrdinaryEvidence p379 Degree7Ordinary.domain := extract 379 p379 rfl

private def p380 : TraceProfile := ⟨⟨11, 7, (20505/32768), (16235/65536), (22853/65536), (67064824/10000000000), ⟨(5/4), (83/64)⟩⟩, 0, 7, 5⟩
private theorem valid380 : OrdinaryEvidence p380 Degree7Ordinary.domain := extract 380 p380 rfl

private def p381 : TraceProfile := ⟨⟨11, 7, (42017/65536), (8069/32768), (22265/65536), (254691174/10000000000), ⟨(41/32), (85/64)⟩⟩, 0, 7, 5⟩
private theorem valid381 : OrdinaryEvidence p381 Degree7Ordinary.domain := extract 381 p381 rfl

private def p382 : TraceProfile := ⟨⟨11, 7, (18601/32768), (15981/65536), (9151/32768), (1264574983/10000000000), ⟨(85/64), (11/8)⟩⟩, 0, 7, 5⟩
private theorem valid382 : OrdinaryEvidence p382 Degree7Ordinary.domain := extract 382 p382 rfl

private def p384 : TraceProfile := ⟨⟨11, 7, (20875/32768), (12147/32768), (19681/65536), (478445634/10000000000), ⟨(175/128), (89/64)⟩⟩, 0, 7, 5⟩
private theorem valid384 : OrdinaryEvidence p384 Degree7Ordinary.domain := extract 384 p384 rfl

private def p387 : TraceProfile := ⟨⟨11, 7, (57577/65536), (9311/32768), (4857/16384), (-41781640/10000000000), ⟨(177/128), (45/32)⟩⟩, 0, 7, 5⟩
private theorem valid387 : OrdinaryEvidence p387 Degree7Ordinary.domain := extract 387 p387 rfl

private def p390 : TraceProfile := ⟨⟨11, 7, (40567/65536), (589/2048), (16633/65536), (958632383/10000000000), ⟨(85/64), (173/128)⟩⟩, 0, 7, 5⟩
private theorem valid390 : OrdinaryEvidence p390 Degree7Ordinary.domain := extract 390 p390 rfl

private def p393 : TraceProfile := ⟨⟨11, 7, (2565/4096), (18785/65536), (8209/32768), (1043860711/10000000000), ⟨(43/32), (175/128)⟩⟩, 0, 7, 5⟩
private theorem valid393 : OrdinaryEvidence p393 Degree7Ordinary.domain := extract 393 p393 rfl

private def p396 : TraceProfile := ⟨⟨11, 7, (58545/65536), (2315/8192), (1191/4096), (20654406/10000000000), ⟨(45/32), (183/128)⟩⟩, 0, 7, 5⟩
private theorem valid396 : OrdinaryEvidence p396 Degree7Ordinary.domain := extract 396 p396 rfl

private def p399 : TraceProfile := ⟨⟨11, 7, (29595/32768), (11993/32768), (2779/8192), (-563701775/10000000000), ⟨(91/64), (185/128)⟩⟩, 0, 7, 5⟩
private theorem valid399 : OrdinaryEvidence p399 Degree7Ordinary.domain := extract 399 p399 rfl

private def p402 : TraceProfile := ⟨⟨11, 7, (60157/65536), (11925/32768), (1363/4096), (-432979269/10000000000), ⟨(185/128), (47/32)⟩⟩, 0, 7, 5⟩
private theorem valid402 : OrdinaryEvidence p402 Degree7Ordinary.domain := extract 402 p402 rfl

private def p405 : TraceProfile := ⟨⟨11, 7, (60803/65536), (23757/65536), (9109/32768), (61281533/10000000000), ⟨(187/128), (95/64)⟩⟩, 0, 7, 5⟩
private theorem valid405 : OrdinaryEvidence p405 Degree7Ordinary.domain := extract 405 p405 rfl

private def p410 : TraceProfile := ⟨⟨11, 7, (30885/32768), (23617/65536), (1117/4096), (96809830/10000000000), ⟨(95/64), (193/128)⟩⟩, 0, 7, 5⟩
private theorem valid410 : OrdinaryEvidence p410 Degree7Ordinary.domain := extract 410 p410 rfl

private def p413 : TraceProfile := ⟨⟨11, 7, (62415/65536), (11761/32768), (8823/32768), (127131088/10000000000), ⟨(3/2), (195/128)⟩⟩, 0, 7, 5⟩
private theorem valid413 : OrdinaryEvidence p413 Degree7Ordinary.domain := extract 413 p413 rfl

private def p416 : TraceProfile := ⟨⟨11, 7, (63383/65536), (11689/32768), (17313/65536), (180870576/10000000000), ⟨(195/128), (99/64)⟩⟩, 0, 7, 5⟩
private theorem valid416 : OrdinaryEvidence p416 Degree7Ordinary.domain := extract 416 p416 rfl

private def p419 : TraceProfile := ⟨⟨11, 7, (16007/16384), (11641/32768), (2137/8192), (220942582/10000000000), ⟨(197/128), (25/16)⟩⟩, 0, 7, 5⟩
private theorem valid419 : OrdinaryEvidence p419 Degree7Ordinary.domain := extract 419 p419 rfl

private def p425 : TraceProfile := ⟨⟨11, 7, (11413/32768), (20829/65536), (16093/65536), (2957316667/10000000000), ⟨(95/64), (49/32)⟩⟩, 0, 7, 5⟩
private theorem valid425 : OrdinaryEvidence p425 Degree7Ordinary.domain := extract 425 p425 rfl

private def p426 : TraceProfile := ⟨⟨11, 7, (5825/16384), (5165/16384), (7845/32768), (3134442880/10000000000), ⟨(97/64), (25/16)⟩⟩, 0, 7, 5⟩
private theorem valid426 : OrdinaryEvidence p426 Degree7Ordinary.domain := extract 426 p426 rfl

private def p428 : TraceProfile := ⟨⟨11, 7, (8709/16384), (8129/32768), (4915/16384), (706434823/10000000000), ⟨(5/4), (41/32)⟩⟩, 0, 7, 5⟩
private theorem valid428 : OrdinaryEvidence p428 Degree7Ordinary.domain := extract 428 p428 rfl

private def p431 : TraceProfile := ⟨⟨11, 7, (35267/65536), (16211/65536), (19405/65536), (800486826/10000000000), ⟨(81/64), (83/64)⟩⟩, 0, 7, 5⟩
private theorem valid431 : OrdinaryEvidence p431 Degree7Ordinary.domain := extract 431 p431 rfl

private def p434 : TraceProfile := ⟨⟨11, 7, (35697/65536), (8081/32768), (9577/32768), (894054191/10000000000), ⟨(41/32), (21/16)⟩⟩, 0, 7, 5⟩
private theorem valid434 : OrdinaryEvidence p434 Degree7Ordinary.domain := extract 434 p434 rfl

private def p437 : TraceProfile := ⟨⟨11, 7, (36127/65536), (1007/4096), (9453/32768), (987046538/10000000000), ⟨(83/64), (85/64)⟩⟩, 0, 7, 5⟩
private theorem valid437 : OrdinaryEvidence p437 Degree7Ordinary.domain := extract 437 p437 rfl

private def p455 : TraceProfile := ⟨⟨11, 7, (18171/32768), (16087/65536), (587/2048), (984734354/10000000000), ⟨(21/16), (85/64)⟩⟩, 0, 7, 5⟩
private theorem valid455 : OrdinaryEvidence p455 Degree7Ordinary.domain := extract 455 p455 rfl

private def p463 : TraceProfile := ⟨⟨11, 7, (8763/16384), (16235/65536), (4883/16384), (703992463/10000000000), ⟨(81/64), (41/32)⟩⟩, 0, 7, 5⟩
private theorem valid463 : OrdinaryEvidence p463 Degree7Ordinary.domain := extract 463 p463 rfl

private def p467 : TraceProfile := ⟨⟨11, 7, (2231/8192), (19015/65536), (419/2048), (2557320155/10000000000), ⟨(165/128), (167/128)⟩⟩, 0, 7, 5⟩
private theorem valid467 : OrdinaryEvidence p467 Degree7Ordinary.domain := extract 467 p467 rfl

private def p468 : TraceProfile := ⟨⟨11, 7, (4489/8192), (8069/32768), (9515/32768), (891689605/10000000000), ⟨(83/64), (21/16)⟩⟩, 0, 7, 5⟩
private theorem valid468 : OrdinaryEvidence p468 Degree7Ordinary.domain := extract 468 p468 rfl

private def p472 : TraceProfile := ⟨⟨11, 7, (18063/65536), (4739/16384), (6617/32768), (2650283749/10000000000), ⟨(167/128), (169/128)⟩⟩, 0, 7, 5⟩
private theorem valid472 : OrdinaryEvidence p472 Degree7Ordinary.domain := extract 472 p472 rfl

private def p474 : TraceProfile := ⟨⟨11, 7, (37847/65536), (20093/65536), (5509/16384), (-68234505/10000000000), ⟨(167/128), (169/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid474 : OrdinaryEvidence p474 Degree7Ordinary.domain := extract 474 p474 rfl

private def p475 : TraceProfile := ⟨⟨11, 7, (42223/65536), (1513/4096), (4857/16384), (569321891/10000000000), ⟨(177/128), (45/32)⟩⟩, 0, 7, 5⟩
private theorem valid475 : OrdinaryEvidence p475 Degree7Ordinary.domain := extract 475 p475 rfl

private def p476 : TraceProfile := ⟨⟨11, 7, (42105/65536), (12115/32768), (19491/65536), (443672001/10000000000), ⟨(177/128), (179/128)⟩⟩, 0, 7, 5⟩
private theorem valid476 : OrdinaryEvidence p476 Degree7Ordinary.domain := extract 476 p476 rfl

private def p478 : TraceProfile := ⟨⟨11, 7, (28869/32768), (18605/65536), (19365/65536), (-175037102/10000000000), ⟨(89/64), (45/32)⟩⟩, 0, 7, 5⟩
private theorem valid478 : OrdinaryEvidence p478 Degree7Ordinary.domain := extract 478 p478 rfl

private def p480 : TraceProfile := ⟨⟨11, 7, (1301/2048), (1169/4096), (16155/65536), (1080080796/10000000000), ⟨(175/128), (177/128)⟩⟩, 0, 7, 5⟩
private theorem valid480 : OrdinaryEvidence p480 Degree7Ordinary.domain := extract 480 p480 rfl

private def p482 : TraceProfile := ⟨⟨11, 7, (10467/16384), (24273/65536), (19617/65536), (398168409/10000000000), ⟨(11/8), (89/64)⟩⟩, 0, 7, 5⟩
private theorem valid482 : OrdinaryEvidence p482 Degree7Ordinary.domain := extract 482 p482 rfl

private def p484 : TraceProfile := ⟨⟨11, 7, (10467/32768), (671/2048), (8917/32768), (2222910452/10000000000), ⟨(87/64), (45/32)⟩⟩, 0, 7, 5⟩
private theorem valid484 : OrdinaryEvidence p484 Degree7Ordinary.domain := extract 484 p484 rfl

private def p485 : TraceProfile := ⟨⟨11, 7, (34621/65536), (16281/65536), (19789/65536), (609316623/10000000000), ⟨(5/4), (81/64)⟩⟩, 0, 7, 5⟩
private theorem valid485 : OrdinaryEvidence p485 Degree7Ordinary.domain := extract 485 p485 rfl

private def p497 : TraceProfile := ⟨⟨11, 7, (9349/16384), (5039/16384), (22315/65536), (-171025629/10000000000), ⟨(165/128), (167/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid497 : OrdinaryEvidence p497 Degree7Ordinary.domain := extract 497 p497 rfl

private def p503 : TraceProfile := ⟨⟨11, 7, (36495/65536), (20275/65536), (5721/16384), (-378908125/10000000000), ⟨(161/128), (163/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid503 : OrdinaryEvidence p503 Degree7Ordinary.domain := extract 503 p503 rfl

private def p504 : TraceProfile := ⟨⟨11, 7, (18473/32768), (2527/8192), (22597/65536), (-274535483/10000000000), ⟨(163/128), (165/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid504 : OrdinaryEvidence p504 Degree7Ordinary.domain := extract 504 p504 rfl

private def p505 : TraceProfile := ⟨⟨11, 7, (36721/65536), (10123/32768), (5685/16384), (-326685649/10000000000), ⟨(81/64), (41/32)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid505 : OrdinaryEvidence p505 Degree7Ordinary.domain := extract 505 p505 rfl

private def p506 : TraceProfile := ⟨⟨11, 7, (18135/32768), (1269/4096), (5757/16384), (-431399239/10000000000), ⟨(5/4), (81/64)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid506 : OrdinaryEvidence p506 Degree7Ordinary.domain := extract 506 p506 rfl

private def p507 : TraceProfile := ⟨⟨11, 7, (4759/8192), (20061/65536), (21897/65536), (-17055228/10000000000), ⟨(21/16), (85/64)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid507 : OrdinaryEvidence p507 Degree7Ordinary.domain := extract 507 p507 rfl

private def p509 : TraceProfile := ⟨⟨11, 7, (18811/32768), (5031/16384), (22175/65536), (-119502176/10000000000), ⟨(83/64), (21/16)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid509 : OrdinaryEvidence p509 Degree7Ordinary.domain := extract 509 p509 rfl

private def p511 : TraceProfile := ⟨⟨11, 7, (6853/16384), (20061/65536), (4399/16384), (1135373938/10000000000), ⟨(21/16), (85/64)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid511 : OrdinaryEvidence p511 Degree7Ordinary.domain := extract 511 p511 rfl

private def p517 : TraceProfile := ⟨⟨11, 7, (40449/65536), (1179/4096), (16687/65536), (904079552/10000000000), ⟨(85/64), (43/32)⟩⟩, 0, 7, 5⟩
private theorem valid517 : OrdinaryEvidence p517 Degree7Ordinary.domain := extract 517 p517 rfl

private def p519 : TraceProfile := ⟨⟨11, 7, (20343/32768), (18833/65536), (16579/65536), (902734126/10000000000), ⟨(171/128), (173/128)⟩⟩, 0, 7, 5⟩
private theorem valid519 : OrdinaryEvidence p519 Degree7Ordinary.domain := extract 519 p519 rfl

private def p521 : TraceProfile := ⟨⟨11, 7, (20461/32768), (18801/65536), (2059/8192), (947304101/10000000000), ⟨(43/32), (87/64)⟩⟩, 0, 7, 5⟩
private theorem valid521 : OrdinaryEvidence p521 Degree7Ordinary.domain := extract 521 p521 rfl

private def p523 : TraceProfile := ⟨⟨11, 7, (41159/65536), (18769/65536), (16365/65536), (991694765/10000000000), ⟨(173/128), (175/128)⟩⟩, 0, 7, 5⟩
private theorem valid523 : OrdinaryEvidence p523 Degree7Ordinary.domain := extract 523 p523 rfl

private def p524 : TraceProfile := ⟨⟨11, 7, (3467/8192), (4999/16384), (543/2048), (1191324881/10000000000), ⟨(85/64), (43/32)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid524 : OrdinaryEvidence p524 Degree7Ordinary.domain := extract 524 p524 rfl

private def p526 : TraceProfile := ⟨⟨11, 7, (23911/32768), (15391/65536), (21221/65536), (-132034784/10000000000), ⟨(173/128), (175/128)⟩⟩, (4447/16384), 7, 5⟩
private theorem valid526 : OrdinaryEvidence p526 Degree7Ordinary.domain := extract 526 p526 rfl

private def p527 : TraceProfile := ⟨⟨11, 7, (12093/16384), (7669/32768), (5239/16384), (-32434981/10000000000), ⟨(175/128), (177/128)⟩⟩, (4447/16384), 7, 5⟩
private theorem valid527 : OrdinaryEvidence p527 Degree7Ordinary.domain := extract 527 p527 rfl

private def p528 : TraceProfile := ⟨⟨11, 7, (48647/65536), (15311/65536), (20825/65536), (17092346/10000000000), ⟨(11/8), (89/64)⟩⟩, (4447/16384), 7, 5⟩
private theorem valid528 : OrdinaryEvidence p528 Degree7Ordinary.domain := extract 528 p528 rfl

private def p529 : TraceProfile := ⟨⟨11, 7, (24461/32768), (15283/65536), (20695/65536), (66539879/10000000000), ⟨(177/128), (179/128)⟩⟩, (4447/16384), 7, 5⟩
private theorem valid529 : OrdinaryEvidence p529 Degree7Ordinary.domain := extract 529 p529 rfl

private def p530 : TraceProfile := ⟨⟨11, 7, (11887/16384), (15417/65536), (10677/32768), (-179713716/10000000000), ⟨(43/32), (87/64)⟩⟩, (4447/16384), 7, 5⟩
private theorem valid530 : OrdinaryEvidence p530 Degree7Ordinary.domain := extract 530 p530 rfl

private def p531 : TraceProfile := ⟨⟨11, 7, (27899/65536), (19963/65536), (4317/16384), (1241300400/10000000000), ⟨(171/128), (173/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid531 : OrdinaryEvidence p531 Degree7Ordinary.domain := extract 531 p531 rfl

private def p535 : TraceProfile := ⟨⟨11, 7, (28547/65536), (19827/65536), (2105/8192), (1439941339/10000000000), ⟨(175/128), (177/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid535 : OrdinaryEvidence p535 Degree7Ordinary.domain := extract 535 p535 rfl

private def p539 : TraceProfile := ⟨⟨11, 7, (49197/65536), (1907/8192), (10283/32768), (115641566/10000000000), ⟨(89/64), (45/32)⟩⟩, (4447/16384), 7, 5⟩
private theorem valid539 : OrdinaryEvidence p539 Degree7Ordinary.domain := extract 539 p539 rfl

private def p544 : TraceProfile := ⟨⟨11, 7, (14999/16384), (373/1024), (10939/32768), (-571692236/10000000000), ⟨(185/128), (187/128)⟩⟩, 0, 7, 5⟩
private theorem valid544 : OrdinaryEvidence p544 Degree7Ordinary.domain := extract 544 p544 rfl

private def p546 : TraceProfile := ⟨⟨11, 7, (60319/65536), (23827/65536), (10869/32768), (-528222676/10000000000), ⟨(93/64), (47/32)⟩⟩, 0, 7, 5⟩
private theorem valid546 : OrdinaryEvidence p546 Degree7Ordinary.domain := extract 546 p546 rfl

private def p548 : TraceProfile := ⟨⟨11, 7, (60641/65536), (5945/16384), (675/2048), (-484724489/10000000000), ⟨(187/128), (189/128)⟩⟩, 0, 7, 5⟩
private theorem valid548 : OrdinaryEvidence p548 Degree7Ordinary.domain := extract 548 p548 rfl

private def p550 : TraceProfile := ⟨⟨11, 7, (15241/16384), (11867/32768), (10731/32768), (-441500275/10000000000), ⟨(47/32), (95/64)⟩⟩, 0, 7, 5⟩
private theorem valid550 : OrdinaryEvidence p550 Degree7Ordinary.domain := extract 550 p550 rfl

private def p553 : TraceProfile := ⟨⟨11, 7, (58383/65536), (18537/65536), (19117/65536), (-88588831/10000000000), ⟨(45/32), (91/64)⟩⟩, 0, 7, 5⟩
private theorem valid553 : OrdinaryEvidence p553 Degree7Ordinary.domain := extract 553 p553 rfl

private def p555 : TraceProfile := ⟨⟨11, 7, (29353/32768), (18503/65536), (9497/32768), (-45553505/10000000000), ⟨(181/128), (183/128)⟩⟩, 0, 7, 5⟩
private theorem valid555 : OrdinaryEvidence p555 Degree7Ordinary.domain := extract 555 p555 rfl

private def p557 : TraceProfile := ⟨⟨11, 7, (14757/16384), (24009/65536), (697/2048), (-703310034/10000000000), ⟨(91/64), (23/16)⟩⟩, 0, 7, 5⟩
private theorem valid557 : OrdinaryEvidence p557 Degree7Ordinary.domain := extract 557 p557 rfl

private def p559 : TraceProfile := ⟨⟨11, 7, (59351/65536), (5991/16384), (22161/65536), (-659350961/10000000000), ⟨(183/128), (185/128)⟩⟩, 0, 7, 5⟩
private theorem valid559 : OrdinaryEvidence p559 Degree7Ordinary.domain := extract 559 p559 rfl

private def p566 : TraceProfile := ⟨⟨11, 7, (61609/65536), (2955/8192), (8965/32768), (34223777/10000000000), ⟨(95/64), (3/2)⟩⟩, 0, 7, 5⟩
private theorem valid566 : OrdinaryEvidence p566 Degree7Ordinary.domain := extract 566 p566 rfl

private def p568 : TraceProfile := ⟨⟨11, 7, (15483/16384), (23593/65536), (2227/8192), (48405330/10000000000), ⟨(191/128), (193/128)⟩⟩, 0, 7, 5⟩
private theorem valid568 : OrdinaryEvidence p568 Degree7Ordinary.domain := extract 568 p568 rfl

private def p578 : TraceProfile := ⟨⟨11, 7, (51121/65536), (19465/65536), (2461/8192), (230876867/10000000000), ⟨(185/128), (187/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid578 : OrdinaryEvidence p578 Degree7Ordinary.domain := extract 578 p578 rfl

private def p579 : TraceProfile := ⟨⟨11, 7, (30169/65536), (19465/65536), (3955/16384), (1849553675/10000000000), ⟨(185/128), (187/128)⟩⟩, (4447/16384), 7, 5⟩
private theorem valid579 : OrdinaryEvidence p579 Degree7Ordinary.domain := extract 579 p579 rfl

private def p580 : TraceProfile := ⟨⟨11, 7, (51395/65536), (4857/16384), (9783/32768), (199947509/10000000000), ⟨(93/64), (47/32)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid580 : OrdinaryEvidence p580 Degree7Ordinary.domain := extract 580 p580 rfl

private def p581 : TraceProfile := ⟨⟨11, 7, (25835/32768), (9695/32768), (4861/16384), (246536379/10000000000), ⟨(187/128), (189/128)⟩⟩, (12171/65536), 7, 5⟩
private theorem valid581 : OrdinaryEvidence p581 Degree7Ordinary.domain := extract 581 p581 rfl

private def p583 : TraceProfile := ⟨⟨11, 7, (21289/32768), (2419/8192), (4831/16384), (773638804/10000000000), ⟨(47/32), (95/64)⟩⟩, (4447/16384), 7, 5⟩
private theorem valid583 : OrdinaryEvidence p583 Degree7Ordinary.domain := extract 583 p583 rfl

private def p584 : TraceProfile := ⟨⟨11, 7, (41001/65536), (19613/65536), (4055/16384), (1074695310/10000000000), ⟨(181/128), (183/128)⟩⟩, (3745/32768), 7, 5⟩
private theorem valid584 : OrdinaryEvidence p584 Degree7Ordinary.domain := extract 584 p584 rfl

private def p586 : TraceProfile := ⟨⟨11, 7, (5097/8192), (19649/65536), (16321/65536), (1053457527/10000000000), ⟨(45/32), (91/64)⟩⟩, (3745/32768), 7, 5⟩
private theorem valid586 : OrdinaryEvidence p586 Degree7Ordinary.domain := extract 586 p586 rfl

private def p588 : TraceProfile := ⟨⟨11, 7, (20613/32768), (2447/8192), (16119/65536), (1110680325/10000000000), ⟨(91/64), (23/16)⟩⟩, (3745/32768), 7, 5⟩
private theorem valid588 : OrdinaryEvidence p588 Degree7Ordinary.domain := extract 588 p588 rfl

private def p590 : TraceProfile := ⟨⟨11, 7, (10363/16384), (4885/16384), (16019/65536), (1155902074/10000000000), ⟨(183/128), (185/128)⟩⟩, (3745/32768), 7, 5⟩
private theorem valid590 : OrdinaryEvidence p590 Degree7Ordinary.domain := extract 590 p590 rfl

private def p594 : TraceProfile := ⟨⟨11, 7, (52495/65536), (6001/16384), (9543/32768), (156738335/10000000000), ⟨(95/64), (3/2)⟩⟩, (3745/32768), 7, 5⟩
private theorem valid594 : OrdinaryEvidence p594 Degree7Ordinary.domain := extract 594 p594 rfl

private def p597 : TraceProfile := ⟨⟨11, 7, (31127/32768), (11773/32768), (17703/65536), (63715139/10000000000), ⟨(3/2), (97/64)⟩⟩, 0, 7, 5⟩
private theorem valid597 : OrdinaryEvidence p597 Degree7Ordinary.domain := extract 597 p597 rfl

private def p599 : TraceProfile := ⟨⟨11, 7, (62577/65536), (11749/32768), (8795/32768), (80411512/10000000000), ⟨(193/128), (195/128)⟩⟩, 0, 7, 5⟩
private theorem valid599 : OrdinaryEvidence p599 Degree7Ordinary.domain := extract 599 p599 rfl

private def p600 : TraceProfile := ⟨⟨11, 7, (26385/32768), (5989/16384), (2371/8192), (159931217/10000000000), ⟨(191/128), (193/128)⟩⟩, (3745/32768), 7, 5⟩
private theorem valid600 : OrdinaryEvidence p600 Degree7Ordinary.domain := extract 600 p600 rfl

private def p602 : TraceProfile := ⟨⟨11, 7, (31611/32768), (11701/32768), (2171/8192), (116438940/10000000000), ⟨(195/128), (197/128)⟩⟩, 0, 7, 5⟩
private theorem valid602 : OrdinaryEvidence p602 Degree7Ordinary.domain := extract 602 p602 rfl

private def p604 : TraceProfile := ⟨⟨11, 7, (7943/8192), (11677/32768), (17259/65536), (135580422/10000000000), ⟨(49/32), (99/64)⟩⟩, 0, 7, 5⟩
private theorem valid604 : OrdinaryEvidence p604 Degree7Ordinary.domain := extract 604 p604 rfl

private def p606 : TraceProfile := ⟨⟨11, 7, (63867/65536), (11653/32768), (8575/32768), (155827706/10000000000), ⟨(197/128), (199/128)⟩⟩, 0, 7, 5⟩
private theorem valid606 : OrdinaryEvidence p606 Degree7Ordinary.domain := extract 606 p606 rfl

private def p608 : TraceProfile := ⟨⟨11, 7, (64189/65536), (11629/32768), (8521/32768), (176909877/10000000000), ⟨(99/64), (25/16)⟩⟩, 0, 7, 5⟩
private theorem valid608 : OrdinaryEvidence p608 Degree7Ordinary.domain := extract 608 p608 rfl

private def p615 : TraceProfile := ⟨⟨11, 7, (16249/16384), (723/2048), (16775/65536), (326357518/10000000000), ⟨(25/16), (203/128)⟩⟩, 0, 7, 5⟩
private theorem valid615 : OrdinaryEvidence p615 Degree7Ordinary.domain := extract 615 p615 rfl

private def p618 : TraceProfile := ⟨⟨11, 7, (65641/65536), (11519/32768), (16565/65536), (407298237/10000000000), ⟨(101/64), (205/128)⟩⟩, 0, 7, 5⟩
private theorem valid618 : OrdinaryEvidence p618 Degree7Ordinary.domain := extract 618 p618 rfl

private def p621 : TraceProfile := ⟨⟨11, 7, (66609/65536), (22891/65536), (16257/65536), (527585507/10000000000), ⟨(205/128), (13/8)⟩⟩, 0, 7, 5⟩
private theorem valid621 : OrdinaryEvidence p621 Degree7Ordinary.domain := extract 621 p621 rfl

private def p624 : TraceProfile := ⟨⟨11, 7, (33627/32768), (2849/8192), (16055/65536), (607236281/10000000000), ⟨(207/128), (105/64)⟩⟩, 0, 7, 5⟩
private theorem valid624 : OrdinaryEvidence p624 Degree7Ordinary.domain := extract 624 p624 rfl

private def p627 : TraceProfile := ⟨⟨11, 7, (68221/65536), (22643/65536), (7879/32768), (725806161/10000000000), ⟨(105/64), (213/128)⟩⟩, 0, 7, 5⟩
private theorem valid627 : OrdinaryEvidence p627 Degree7Ordinary.domain := extract 627 p627 rfl

private def p630 : TraceProfile := ⟨⟨11, 7, (68867/65536), (1409/4096), (3891/16384), (804120602/10000000000), ⟨(53/32), (215/128)⟩⟩, 0, 7, 5⟩
private theorem valid630 : OrdinaryEvidence p630 Degree7Ordinary.domain := extract 630 p630 rfl

private def p633 : TraceProfile := ⟨⟨11, 7, (34917/32768), (11197/32768), (7639/32768), (920915931/10000000000), ⟨(215/128), (109/64)⟩⟩, 0, 7, 5⟩
private theorem valid633 : OrdinaryEvidence p633 Degree7Ordinary.domain := extract 633 p633 rfl

private def p636 : TraceProfile := ⟨⟨11, 7, (70479/65536), (22295/65536), (3773/16384), (997976016/10000000000), ⟨(217/128), (55/32)⟩⟩, 0, 7, 5⟩
private theorem valid636 : OrdinaryEvidence p636 Degree7Ordinary.domain := extract 636 p636 rfl

private def p640 : TraceProfile := ⟨⟨11, 7, (71447/65536), (22145/65536), (14817/65536), (1112899670/10000000000), ⟨(55/32), (223/128)⟩⟩, 0, 7, 5⟩
private theorem valid640 : OrdinaryEvidence p640 Degree7Ordinary.domain := extract 640 p640 rfl

private def p643 : TraceProfile := ⟨⟨11, 7, (18023/16384), (22045/65536), (14637/65536), (1188940627/10000000000), ⟨(111/64), (225/128)⟩⟩, 0, 7, 5⟩
private theorem valid643 : OrdinaryEvidence p643 Degree7Ordinary.domain := extract 643 p643 rfl

private def p646 : TraceProfile := ⟨⟨11, 7, (18265/16384), (21895/65536), (14373/65536), (1302013130/10000000000), ⟨(225/128), (57/32)⟩⟩, 0, 7, 5⟩
private theorem valid646 : OrdinaryEvidence p646 Degree7Ordinary.domain := extract 646 p646 rfl

private def p649 : TraceProfile := ⟨⟨11, 7, (73705/65536), (5449/16384), (1775/8192), (1376830105/10000000000), ⟨(227/128), (115/64)⟩⟩, 0, 7, 5⟩
private theorem valid649 : OrdinaryEvidence p649 Degree7Ordinary.domain := extract 649 p649 rfl

private def p654 : TraceProfile := ⟨⟨11, 7, (24009/65536), (10201/32768), (15107/65536), (3395734750/10000000000), ⟨(25/16), (103/64)⟩⟩, 0, 7, 5⟩
private theorem valid654 : OrdinaryEvidence p654 Degree7Ordinary.domain := extract 654 p654 rfl

private def p655 : TraceProfile := ⟨⟨11, 7, (12241/32768), (5057/16384), (14733/65536), (3566862295/10000000000), ⟨(51/32), (105/64)⟩⟩, 0, 7, 5⟩
private theorem valid655 : OrdinaryEvidence p655 Degree7Ordinary.domain := extract 655 p655 rfl

private def p659 : TraceProfile := ⟨⟨11, 7, (3149/8192), (19965/65536), (14193/65536), (3819233290/10000000000), ⟨(105/64), (27/16)⟩⟩, 0, 7, 5⟩
private theorem valid659 : OrdinaryEvidence p659 Degree7Ordinary.domain := extract 659 p659 rfl

private def p662 : TraceProfile := ⟨⟨11, 7, (25665/65536), (4947/16384), (13847/65536), (3984696103/10000000000), ⟨(107/64), (55/32)⟩⟩, 0, 7, 5⟩
private theorem valid662 : OrdinaryEvidence p662 Degree7Ordinary.domain := extract 662 p662 rfl

private def p674 : TraceProfile := ⟨⟨11, 7, (26375/65536), (19523/65536), (13347/65536), (4228548659/10000000000), ⟨(55/32), (113/64)⟩⟩, 0, 7, 5⟩
private theorem valid674 : OrdinaryEvidence p674 Degree7Ordinary.domain := extract 674 p674 rfl

private def p677 : TraceProfile := ⟨⟨11, 7, (839/2048), (19347/65536), (6513/32768), (4388324249/10000000000), ⟨(7/4), (115/64)⟩⟩, 0, 7, 5⟩
private theorem valid677 : OrdinaryEvidence p677 Degree7Ordinary.domain := extract 677 p677 rfl

private def p681 : TraceProfile := ⟨⟨11, 7, (27557/65536), (19083/65536), (3141/16384), (4659257256/10000000000), ⟨(115/64), (59/32)⟩⟩, 0, 7, 5⟩
private theorem valid681 : OrdinaryEvidence p681 Degree7Ordinary.domain := extract 681 p681 rfl

private def p686 : TraceProfile := ⟨⟨11, 7, (35643/32768), (11085/32768), (7431/32768), (1005645255/10000000000), ⟨(55/32), (111/64)⟩⟩, 0, 7, 5⟩
private theorem valid686 : OrdinaryEvidence p686 Degree7Ordinary.domain := extract 686 p686 rfl

private def p688 : TraceProfile := ⟨⟨11, 7, (8951/8192), (2765/8192), (3693/16384), (1044024106/10000000000), ⟨(221/128), (223/128)⟩⟩, 0, 7, 5⟩
private theorem valid688 : OrdinaryEvidence p688 Degree7Ordinary.domain := extract 688 p688 rfl

private def p690 : TraceProfile := ⟨⟨11, 7, (71931/65536), (11035/32768), (7341/32768), (1082255818/10000000000), ⟨(111/64), (7/4)⟩⟩, 0, 7, 5⟩
private theorem valid690 : OrdinaryEvidence p690 Degree7Ordinary.domain := extract 690 p690 rfl

private def p692 : TraceProfile := ⟨⟨11, 7, (72253/65536), (5505/16384), (14593/65536), (1120411115/10000000000), ⟨(223/128), (225/128)⟩⟩, 0, 7, 5⟩
private theorem valid692 : OrdinaryEvidence p692 Degree7Ordinary.domain := extract 692 p692 rfl

private def p693 : TraceProfile := ⟨⟨11, 7, (72899/65536), (685/2048), (901/4096), (1196290309/10000000000), ⟨(225/128), (227/128)⟩⟩, 0, 7, 5⟩
private theorem valid693 : OrdinaryEvidence p693 Degree7Ordinary.domain := extract 693 p693 rfl

private def p695 : TraceProfile := ⟨⟨11, 7, (73221/65536), (10935/32768), (14329/65536), (1234084504/10000000000), ⟨(113/64), (57/32)⟩⟩, 0, 7, 5⟩
private theorem valid695 : OrdinaryEvidence p695 Degree7Ordinary.domain := extract 695 p695 rfl

private def p697 : TraceProfile := ⟨⟨11, 7, (9193/8192), (21821/65536), (14243/65536), (1271582698/10000000000), ⟨(227/128), (229/128)⟩⟩, 0, 7, 5⟩
private theorem valid697 : OrdinaryEvidence p697 Degree7Ordinary.domain := extract 697 p697 rfl

private def p699 : TraceProfile := ⟨⟨11, 7, (36933/32768), (21771/65536), (14157/65536), (1309202981/10000000000), ⟨(57/32), (115/64)⟩⟩, 0, 7, 5⟩
private theorem valid699 : OrdinaryEvidence p699 Degree7Ordinary.domain := extract 699 p699 rfl

private def p705 : TraceProfile := ⟨⟨11, 7, (19031/16384), (21423/65536), (6787/32768), (1568863502/10000000000), ⟨(235/128), (237/128)⟩⟩, 0, 7, 5⟩
private theorem valid705 : OrdinaryEvidence p705 Degree7Ordinary.domain := extract 705 p705 rfl

private def p707 : TraceProfile := ⟨⟨11, 7, (76447/65536), (10687/32768), (6747/32768), (1605398168/10000000000), ⟨(59/32), (119/64)⟩⟩, 0, 7, 5⟩
private theorem valid707 : OrdinaryEvidence p707 Degree7Ordinary.domain := extract 707 p707 rfl

private def p715 : TraceProfile := ⟨⟨11, 7, (18789/16384), (5393/16384), (3455/16384), (1458269855/10000000000), ⟨(29/16), (117/64)⟩⟩, 0, 7, 5⟩
private theorem valid715 : OrdinaryEvidence p715 Degree7Ordinary.domain := extract 715 p715 rfl

private def p717 : TraceProfile := ⟨⟨11, 7, (75479/65536), (10761/32768), (13737/65536), (1495260804/10000000000), ⟨(233/128), (235/128)⟩⟩, 0, 7, 5⟩
private theorem valid717 : OrdinaryEvidence p717 Degree7Ordinary.domain := extract 717 p717 rfl

private def p719 : TraceProfile := ⟨⟨11, 7, (74511/65536), (21671/65536), (13987/65536), (1384029349/10000000000), ⟨(115/64), (29/16)⟩⟩, 0, 7, 5⟩
private theorem valid719 : OrdinaryEvidence p719 Degree7Ordinary.domain := extract 719 p719 rfl

private def p721 : TraceProfile := ⟨⟨11, 7, (37417/32768), (10811/32768), (13903/65536), (1421139586/10000000000), ⟨(231/128), (233/128)⟩⟩, 0, 7, 5⟩
private theorem valid721 : OrdinaryEvidence p721 Degree7Ordinary.domain := extract 721 p721 rfl

private def p722 : TraceProfile := ⟨⟨11, 7, (76769/65536), (5331/16384), (13413/65536), (1642075906/10000000000), ⟨(237/128), (239/128)⟩⟩, 0, 7, 5⟩
private theorem valid722 : OrdinaryEvidence p722 Degree7Ordinary.domain := extract 722 p722 rfl

private def p724 : TraceProfile := ⟨⟨11, 7, (19273/16384), (21275/65536), (6667/32768), (1678400632/10000000000), ⟨(119/64), (15/8)⟩⟩, 0, 7, 5⟩
private theorem valid724 : OrdinaryEvidence p724 Degree7Ordinary.domain := extract 724 p724 rfl

private def p734 : TraceProfile := ⟨⟨11, 7, (17015/16384), (5667/16384), (15807/65536), (615707754/10000000000), ⟨(105/64), (53/32)⟩⟩, 0, 7, 5⟩
private theorem valid734 : OrdinaryEvidence p734 Degree7Ordinary.domain := extract 734 p734 rfl

private def p736 : TraceProfile := ⟨⟨11, 7, (68383/65536), (11309/32768), (7855/32768), (655192767/10000000000), ⟨(211/128), (213/128)⟩⟩, 0, 7, 5⟩
private theorem valid736 : OrdinaryEvidence p736 Degree7Ordinary.domain := extract 736 p736 rfl

private def p781 : TraceProfile := ⟨⟨11, 7, (39675/32768), (20931/65536), (12795/65536), (1930285263/10000000000), ⟨(245/128), (247/128)⟩⟩, 0, 7, 5⟩
private theorem valid781 : OrdinaryEvidence p781 Degree7Ordinary.domain := extract 781 p781 rfl

private def p783 : TraceProfile := ⟨⟨11, 7, (9959/8192), (10441/32768), (795/4096), (1965892484/10000000000), ⟨(123/64), (31/16)⟩⟩, 0, 7, 5⟩
private theorem valid783 : OrdinaryEvidence p783 Degree7Ordinary.domain := extract 783 p783 rfl

private def p786 : TraceProfile := ⟨⟨11, 7, (79995/65536), (25641/65536), (6323/32768), (1763680150/10000000000), ⟨(247/128), (249/128)⟩⟩, 0, 7, 5⟩
private theorem valid786 : OrdinaryEvidence p786 Degree7Ordinary.domain := extract 786 p786 rfl

private def p788 : TraceProfile := ⟨⟨11, 7, (80317/65536), (12791/32768), (3143/16384), (1788738115/10000000000), ⟨(31/16), (125/64)⟩⟩, 0, 7, 5⟩
private theorem valid788 : OrdinaryEvidence p788 Degree7Ordinary.domain := extract 788 p788 rfl

private def p792 : TraceProfile := ⟨⟨11, 7, (80963/65536), (12731/32768), (12427/65536), (1838750078/10000000000), ⟨(125/64), (63/32)⟩⟩, 0, 7, 5⟩
private theorem valid792 : OrdinaryEvidence p792 Degree7Ordinary.domain := extract 792 p792 rfl

private def p794 : TraceProfile := ⟨⟨11, 7, (81285/65536), (25403/65536), (12355/65536), (1864143119/10000000000), ⟨(251/128), (253/128)⟩⟩, 0, 7, 5⟩
private theorem valid794 : OrdinaryEvidence p794 Degree7Ordinary.domain := extract 794 p794 rfl

private def p797 : TraceProfile := ⟨⟨11, 7, (10201/8192), (25343/65536), (12283/65536), (1889768684/10000000000), ⟨(63/32), (127/64)⟩⟩, 0, 7, 5⟩
private theorem valid797 : OrdinaryEvidence p797 Degree7Ordinary.domain := extract 797 p797 rfl

private def p799 : TraceProfile := ⟨⟨11, 7, (40965/32768), (6321/16384), (3053/16384), (1915502311/10000000000), ⟨(253/128), (255/128)⟩⟩, 0, 7, 5⟩
private theorem valid799 : OrdinaryEvidence p799 Degree7Ordinary.domain := extract 799 p799 rfl

private def p803 : TraceProfile := ⟨⟨11, 7, (20805/16384), (3131/8192), (5967/32768), (2019301303/10000000000), ⟨(257/128), (259/128)⟩⟩, 0, 7, 5⟩
private theorem valid803 : OrdinaryEvidence p803 Degree7Ordinary.domain := extract 803 p803 rfl

private def p805 : TraceProfile := ⟨⟨11, 7, (83543/65536), (24989/65536), (5933/32768), (2045517176/10000000000), ⟨(129/64), (65/32)⟩⟩, 0, 7, 5⟩
private theorem valid805 : OrdinaryEvidence p805 Degree7Ordinary.domain := extract 805 p805 rfl

private def p807 : TraceProfile := ⟨⟨11, 7, (82575/65536), (12583/32768), (1509/8192), (1967183583/10000000000), ⟨(255/128), (257/128)⟩⟩, 0, 7, 5⟩
private theorem valid807 : OrdinaryEvidence p807 Degree7Ordinary.domain := extract 807 p807 rfl

private def p809 : TraceProfile := ⟨⟨11, 7, (41449/32768), (25107/65536), (12003/65536), (1993080550/10000000000), ⟨2, (129/64)⟩⟩, 0, 7, 5⟩
private theorem valid809 : OrdinaryEvidence p809 Degree7Ordinary.domain := extract 809 p809 rfl

private def p817 : TraceProfile := ⟨⟨11, 7, (77737/65536), (2647/8192), (13177/65536), (1750924473/10000000000), ⟨(15/8), (121/64)⟩⟩, 0, 7, 5⟩
private theorem valid817 : OrdinaryEvidence p817 Degree7Ordinary.domain := extract 817 p817 rfl

private def p819 : TraceProfile := ⟨⟨11, 7, (19515/16384), (21127/65536), (13099/65536), (1787014711/10000000000), ⟨(241/128), (243/128)⟩⟩, 0, 7, 5⟩
private theorem valid819 : OrdinaryEvidence p819 Degree7Ordinary.domain := extract 819 p819 rfl

private def p821 : TraceProfile := ⟨⟨11, 7, (39191/32768), (10539/32768), (6511/32768), (1823031719/10000000000), ⟨(121/64), (61/32)⟩⟩, 0, 7, 5⟩
private theorem valid821 : OrdinaryEvidence p821 Degree7Ordinary.domain := extract 821 p821 rfl

private def p823 : TraceProfile := ⟨⟨11, 7, (78705/65536), (21029/65536), (6473/32768), (1858855046/10000000000), ⟨(243/128), (245/128)⟩⟩, 0, 7, 5⟩
private theorem valid823 : OrdinaryEvidence p823 Degree7Ordinary.domain := extract 823 p823 rfl

private def p835 : TraceProfile := ⟨⟨11, 7, (85801/65536), (12291/32768), (11403/65536), (2232158866/10000000000), ⟨(265/128), (267/128)⟩⟩, 0, 7, 5⟩
private theorem valid835 : OrdinaryEvidence p835 Degree7Ordinary.domain := extract 835 p835 rfl

private def p837 : TraceProfile := ⟨⟨11, 7, (21531/16384), (24525/65536), (11339/65536), (2259163002/10000000000), ⟨(133/64), (67/32)⟩⟩, 0, 7, 5⟩
private theorem valid837 : OrdinaryEvidence p837 Degree7Ordinary.domain := extract 837 p837 rfl

private def p841 : TraceProfile := ⟨⟨11, 7, (21047/16384), (3109/8192), (11731/65536), (2098378241/10000000000), ⟨(65/32), (131/64)⟩⟩, 0, 7, 5⟩
private theorem valid841 : OrdinaryEvidence p841 Degree7Ordinary.domain := extract 841 p841 rfl

private def p843 : TraceProfile := ⟨⟨11, 7, (84511/65536), (12407/32768), (11665/65536), (2124703046/10000000000), ⟨(261/128), (263/128)⟩⟩, 0, 7, 5⟩
private theorem valid843 : OrdinaryEvidence p843 Degree7Ordinary.domain := extract 843 p843 rfl

private def p849 : TraceProfile := ⟨⟨11, 7, (45383/65536), (121/512), (8941/65536), (7235896998/10000000000), ⟨(5/2), (163/64)⟩⟩, 0, 7, 5⟩
private theorem valid849 : OrdinaryEvidence p849 Degree7Ordinary.domain := extract 849 p849 rfl

private def p850 : TraceProfile := ⟨⟨11, 7, (45383/65536), (15349/65536), (8763/65536), (7381054140/10000000000), ⟨(81/32), (165/64)⟩⟩, 0, 7, 5⟩
private theorem valid850 : OrdinaryEvidence p850 Degree7Ordinary.domain := extract 850 p850 rfl

private def p851 : TraceProfile := ⟨⟨11, 7, (45383/65536), (1893/8192), (1063/8192), (7595330850/10000000000), ⟨(165/64), (21/8)⟩⟩, 0, 7, 5⟩
private theorem valid851 : OrdinaryEvidence p851 Degree7Ordinary.domain := extract 851 p851 rfl

private def p852 : TraceProfile := ⟨⟨11, 7, (45383/65536), (7505/32768), (4169/32768), (7735807365/10000000000), ⟨(167/64), (85/32)⟩⟩, 0, 7, 5⟩
private theorem valid852 : OrdinaryEvidence p852 Degree7Ordinary.domain := extract 852 p852 rfl

private def p853 : TraceProfile := ⟨⟨11, 7, (45383/65536), (3703/16384), (8097/65536), (7943251423/10000000000), ⟨(85/32), (173/64)⟩⟩, 0, 7, 5⟩
private theorem valid853 : OrdinaryEvidence p853 Degree7Ordinary.domain := extract 853 p853 rfl

private def p854 : TraceProfile := ⟨⟨11, 7, (45383/65536), (14683/65536), (7941/65536), (8079427522/10000000000), ⟨(43/16), (175/64)⟩⟩, 0, 7, 5⟩
private theorem valid854 : OrdinaryEvidence p854 Degree7Ordinary.domain := extract 854 p854 rfl

def ordinary : OrdinaryTable 7 :=
  ⟨Degree7Ordinary.domain, by decide +kernel, by decide +kernel, fun id =>
    (if id<354 then (if id<139 then (if id<63 then (if id<24 then (if id<9 then (if id<4 then (if id<2 then (if id<1 then (if id=0 then some ⟨p0,valid0⟩ else none) else (if id=1 then some ⟨p1,valid1⟩ else none)) else (if id<3 then (if id=2 then some ⟨p2,valid2⟩ else none) else (if id=3 then some ⟨p3,valid3⟩ else none))) else (if id<6 then (if id<5 then (if id=4 then some ⟨p4,valid4⟩ else none) else (if id=5 then some ⟨p5,valid5⟩ else none)) else (if id<7 then (if id=6 then some ⟨p6,valid6⟩ else none) else (if id<8 then (if id=7 then some ⟨p7,valid7⟩ else none) else (if id=8 then some ⟨p8,valid8⟩ else none))))) else (if id<15 then (if id<11 then (if id<10 then (if id=9 then some ⟨p9,valid9⟩ else none) else (if id=10 then some ⟨p10,valid10⟩ else none)) else (if id<12 then (if id=11 then some ⟨p11,valid11⟩ else none) else (if id<13 then (if id=12 then some ⟨p12,valid12⟩ else none) else (if id=13 then some ⟨p13,valid13⟩ else none)))) else (if id<19 then (if id<17 then (if id=15 then some ⟨p15,valid15⟩ else none) else (if id=17 then some ⟨p17,valid17⟩ else none)) else (if id<21 then (if id=19 then some ⟨p19,valid19⟩ else none) else (if id<22 then (if id=21 then some ⟨p21,valid21⟩ else none) else (if id=22 then some ⟨p22,valid22⟩ else none)))))) else (if id<50 then (if id<34 then (if id<28 then (if id<26 then (if id=24 then some ⟨p24,valid24⟩ else none) else (if id=26 then some ⟨p26,valid26⟩ else none)) else (if id<32 then (if id=28 then some ⟨p28,valid28⟩ else none) else (if id=32 then some ⟨p32,valid32⟩ else none))) else (if id<38 then (if id<36 then (if id=34 then some ⟨p34,valid34⟩ else none) else (if id=36 then some ⟨p36,valid36⟩ else none)) else (if id<43 then (if id=38 then some ⟨p38,valid38⟩ else none) else (if id<48 then (if id=43 then some ⟨p43,valid43⟩ else none) else (if id=48 then some ⟨p48,valid48⟩ else none))))) else (if id<58 then (if id<54 then (if id<52 then (if id=50 then some ⟨p50,valid50⟩ else none) else (if id=52 then some ⟨p52,valid52⟩ else none)) else (if id<56 then (if id=54 then some ⟨p54,valid54⟩ else none) else (if id<57 then (if id=56 then some ⟨p56,valid56⟩ else none) else (if id=57 then some ⟨p57,valid57⟩ else none)))) else (if id<60 then (if id<59 then (if id=58 then some ⟨p58,valid58⟩ else none) else (if id=59 then some ⟨p59,valid59⟩ else none)) else (if id<61 then (if id=60 then some ⟨p60,valid60⟩ else none) else (if id<62 then (if id=61 then some ⟨p61,valid61⟩ else none) else (if id=62 then some ⟨p62,valid62⟩ else none))))))) else (if id<109 then (if id<74 then (if id<67 then (if id<65 then (if id<64 then (if id=63 then some ⟨p63,valid63⟩ else none) else (if id=64 then some ⟨p64,valid64⟩ else none)) else (if id<66 then (if id=65 then some ⟨p65,valid65⟩ else none) else (if id=66 then some ⟨p66,valid66⟩ else none))) else (if id<69 then (if id<68 then (if id=67 then some ⟨p67,valid67⟩ else none) else (if id=68 then some ⟨p68,valid68⟩ else none)) else (if id<70 then (if id=69 then some ⟨p69,valid69⟩ else none) else (if id<72 then (if id=70 then some ⟨p70,valid70⟩ else none) else (if id=72 then some ⟨p72,valid72⟩ else none))))) else (if id<88 then (if id<78 then (if id<76 then (if id=74 then some ⟨p74,valid74⟩ else none) else (if id=76 then some ⟨p76,valid76⟩ else none)) else (if id<79 then (if id=78 then some ⟨p78,valid78⟩ else none) else (if id<86 then (if id=79 then some ⟨p79,valid79⟩ else none) else (if id=86 then some ⟨p86,valid86⟩ else none)))) else (if id<92 then (if id<90 then (if id=88 then some ⟨p88,valid88⟩ else none) else (if id=90 then some ⟨p90,valid90⟩ else none)) else (if id<105 then (if id=92 then some ⟨p92,valid92⟩ else none) else (if id<107 then (if id=105 then some ⟨p105,valid105⟩ else none) else (if id=107 then some ⟨p107,valid107⟩ else none)))))) else (if id<125 then (if id<116 then (if id<113 then (if id<111 then (if id=109 then some ⟨p109,valid109⟩ else none) else (if id=111 then some ⟨p111,valid111⟩ else none)) else (if id<114 then (if id=113 then some ⟨p113,valid113⟩ else none) else (if id<115 then (if id=114 then some ⟨p114,valid114⟩ else none) else (if id=115 then some ⟨p115,valid115⟩ else none)))) else (if id<119 then (if id<117 then (if id=116 then some ⟨p116,valid116⟩ else none) else (if id=117 then some ⟨p117,valid117⟩ else none)) else (if id<121 then (if id=119 then some ⟨p119,valid119⟩ else none) else (if id<123 then (if id=121 then some ⟨p121,valid121⟩ else none) else (if id=123 then some ⟨p123,valid123⟩ else none))))) else (if id<132 then (if id<127 then (if id<126 then (if id=125 then some ⟨p125,valid125⟩ else none) else (if id=126 then some ⟨p126,valid126⟩ else none)) else (if id<128 then (if id=127 then some ⟨p127,valid127⟩ else none) else (if id<130 then (if id=128 then some ⟨p128,valid128⟩ else none) else (if id=130 then some ⟨p130,valid130⟩ else none)))) else (if id<136 then (if id<134 then (if id=132 then some ⟨p132,valid132⟩ else none) else (if id=134 then some ⟨p134,valid134⟩ else none)) else (if id<137 then (if id=136 then some ⟨p136,valid136⟩ else none) else (if id<138 then (if id=137 then some ⟨p137,valid137⟩ else none) else (if id=138 then some ⟨p138,valid138⟩ else none)))))))) else (if id<268 then (if id<238 then (if id<164 then (if id<144 then (if id<142 then (if id<140 then (if id=139 then some ⟨p139,valid139⟩ else none) else (if id=140 then some ⟨p140,valid140⟩ else none)) else (if id<143 then (if id=142 then some ⟨p142,valid142⟩ else none) else (if id=143 then some ⟨p143,valid143⟩ else none))) else (if id<148 then (if id<145 then (if id=144 then some ⟨p144,valid144⟩ else none) else (if id=145 then some ⟨p145,valid145⟩ else none)) else (if id<151 then (if id=148 then some ⟨p148,valid148⟩ else none) else (if id<152 then (if id=151 then some ⟨p151,valid151⟩ else none) else (if id=152 then some ⟨p152,valid152⟩ else none))))) else (if id<171 then (if id<168 then (if id<165 then (if id=164 then some ⟨p164,valid164⟩ else none) else (if id=165 then some ⟨p165,valid165⟩ else none)) else (if id<169 then (if id=168 then some ⟨p168,valid168⟩ else none) else (if id<170 then (if id=169 then some ⟨p169,valid169⟩ else none) else (if id=170 then some ⟨p170,valid170⟩ else none)))) else (if id<235 then (if id<172 then (if id=171 then some ⟨p171,valid171⟩ else none) else (if id=172 then some ⟨p172,valid172⟩ else none)) else (if id<236 then (if id=235 then some ⟨p235,valid235⟩ else none) else (if id<237 then (if id=236 then some ⟨p236,valid236⟩ else none) else (if id=237 then some ⟨p237,valid237⟩ else none)))))) else (if id<248 then (if id<243 then (if id<240 then (if id<239 then (if id=238 then some ⟨p238,valid238⟩ else none) else (if id=239 then some ⟨p239,valid239⟩ else none)) else (if id<241 then (if id=240 then some ⟨p240,valid240⟩ else none) else (if id<242 then (if id=241 then some ⟨p241,valid241⟩ else none) else (if id=242 then some ⟨p242,valid242⟩ else none)))) else (if id<245 then (if id<244 then (if id=243 then some ⟨p243,valid243⟩ else none) else (if id=244 then some ⟨p244,valid244⟩ else none)) else (if id<246 then (if id=245 then some ⟨p245,valid245⟩ else none) else (if id<247 then (if id=246 then some ⟨p246,valid246⟩ else none) else (if id=247 then some ⟨p247,valid247⟩ else none))))) else (if id<254 then (if id<250 then (if id<249 then (if id=248 then some ⟨p248,valid248⟩ else none) else (if id=249 then some ⟨p249,valid249⟩ else none)) else (if id<251 then (if id=250 then some ⟨p250,valid250⟩ else none) else (if id<252 then (if id=251 then some ⟨p251,valid251⟩ else none) else (if id=252 then some ⟨p252,valid252⟩ else none)))) else (if id<260 then (if id<257 then (if id=254 then some ⟨p254,valid254⟩ else none) else (if id=257 then some ⟨p257,valid257⟩ else none)) else (if id<263 then (if id=260 then some ⟨p260,valid260⟩ else none) else (if id<267 then (if id=263 then some ⟨p263,valid263⟩ else none) else (if id=267 then some ⟨p267,valid267⟩ else none))))))) else (if id<304 then (if id<278 then (if id<272 then (if id<270 then (if id<269 then (if id=268 then some ⟨p268,valid268⟩ else none) else (if id=269 then some ⟨p269,valid269⟩ else none)) else (if id<271 then (if id=270 then some ⟨p270,valid270⟩ else none) else (if id=271 then some ⟨p271,valid271⟩ else none))) else (if id<275 then (if id<274 then (if id=272 then some ⟨p272,valid272⟩ else none) else (if id=274 then some ⟨p274,valid274⟩ else none)) else (if id<276 then (if id=275 then some ⟨p275,valid275⟩ else none) else (if id<277 then (if id=276 then some ⟨p276,valid276⟩ else none) else (if id=277 then some ⟨p277,valid277⟩ else none))))) else (if id<290 then (if id<281 then (if id<279 then (if id=278 then some ⟨p278,valid278⟩ else none) else (if id=279 then some ⟨p279,valid279⟩ else none)) else (if id<284 then (if id=281 then some ⟨p281,valid281⟩ else none) else (if id<287 then (if id=284 then some ⟨p284,valid284⟩ else none) else (if id=287 then some ⟨p287,valid287⟩ else none)))) else (if id<296 then (if id<293 then (if id=290 then some ⟨p290,valid290⟩ else none) else (if id=293 then some ⟨p293,valid293⟩ else none)) else (if id<299 then (if id=296 then some ⟨p296,valid296⟩ else none) else (if id<302 then (if id=299 then some ⟨p299,valid299⟩ else none) else (if id=302 then some ⟨p302,valid302⟩ else none)))))) else (if id<331 then (if id<316 then (if id<307 then (if id<305 then (if id=304 then some ⟨p304,valid304⟩ else none) else (if id=305 then some ⟨p305,valid305⟩ else none)) else (if id<310 then (if id=307 then some ⟨p307,valid307⟩ else none) else (if id<313 then (if id=310 then some ⟨p310,valid310⟩ else none) else (if id=313 then some ⟨p313,valid313⟩ else none)))) else (if id<322 then (if id<319 then (if id=316 then some ⟨p316,valid316⟩ else none) else (if id=319 then some ⟨p319,valid319⟩ else none)) else (if id<325 then (if id=322 then some ⟨p322,valid322⟩ else none) else (if id<328 then (if id=325 then some ⟨p325,valid325⟩ else none) else (if id=328 then some ⟨p328,valid328⟩ else none))))) else (if id<339 then (if id<333 then (if id<332 then (if id=331 then some ⟨p331,valid331⟩ else none) else (if id=332 then some ⟨p332,valid332⟩ else none)) else (if id<334 then (if id=333 then some ⟨p333,valid333⟩ else none) else (if id<336 then (if id=334 then some ⟨p334,valid334⟩ else none) else (if id=336 then some ⟨p336,valid336⟩ else none)))) else (if id<345 then (if id<342 then (if id=339 then some ⟨p339,valid339⟩ else none) else (if id=342 then some ⟨p342,valid342⟩ else none)) else (if id<348 then (if id=345 then some ⟨p345,valid345⟩ else none) else (if id<351 then (if id=348 then some ⟨p348,valid348⟩ else none) else (if id=351 then some ⟨p351,valid351⟩ else none))))))))) else (if id<580 then (if id<476 then (if id<399 then (if id<378 then (if id<366 then (if id<360 then (if id<357 then (if id=354 then some ⟨p354,valid354⟩ else none) else (if id=357 then some ⟨p357,valid357⟩ else none)) else (if id<363 then (if id=360 then some ⟨p360,valid360⟩ else none) else (if id=363 then some ⟨p363,valid363⟩ else none))) else (if id<375 then (if id<369 then (if id=366 then some ⟨p366,valid366⟩ else none) else (if id=369 then some ⟨p369,valid369⟩ else none)) else (if id<376 then (if id=375 then some ⟨p375,valid375⟩ else none) else (if id<377 then (if id=376 then some ⟨p376,valid376⟩ else none) else (if id=377 then some ⟨p377,valid377⟩ else none))))) else (if id<384 then (if id<380 then (if id<379 then (if id=378 then some ⟨p378,valid378⟩ else none) else (if id=379 then some ⟨p379,valid379⟩ else none)) else (if id<381 then (if id=380 then some ⟨p380,valid380⟩ else none) else (if id<382 then (if id=381 then some ⟨p381,valid381⟩ else none) else (if id=382 then some ⟨p382,valid382⟩ else none)))) else (if id<390 then (if id<387 then (if id=384 then some ⟨p384,valid384⟩ else none) else (if id=387 then some ⟨p387,valid387⟩ else none)) else (if id<393 then (if id=390 then some ⟨p390,valid390⟩ else none) else (if id<396 then (if id=393 then some ⟨p393,valid393⟩ else none) else (if id=396 then some ⟨p396,valid396⟩ else none)))))) else (if id<431 then (if id<416 then (if id<405 then (if id<402 then (if id=399 then some ⟨p399,valid399⟩ else none) else (if id=402 then some ⟨p402,valid402⟩ else none)) else (if id<410 then (if id=405 then some ⟨p405,valid405⟩ else none) else (if id<413 then (if id=410 then some ⟨p410,valid410⟩ else none) else (if id=413 then some ⟨p413,valid413⟩ else none)))) else (if id<425 then (if id<419 then (if id=416 then some ⟨p416,valid416⟩ else none) else (if id=419 then some ⟨p419,valid419⟩ else none)) else (if id<426 then (if id=425 then some ⟨p425,valid425⟩ else none) else (if id<428 then (if id=426 then some ⟨p426,valid426⟩ else none) else (if id=428 then some ⟨p428,valid428⟩ else none))))) else (if id<467 then (if id<437 then (if id<434 then (if id=431 then some ⟨p431,valid431⟩ else none) else (if id=434 then some ⟨p434,valid434⟩ else none)) else (if id<455 then (if id=437 then some ⟨p437,valid437⟩ else none) else (if id<463 then (if id=455 then some ⟨p455,valid455⟩ else none) else (if id=463 then some ⟨p463,valid463⟩ else none)))) else (if id<472 then (if id<468 then (if id=467 then some ⟨p467,valid467⟩ else none) else (if id=468 then some ⟨p468,valid468⟩ else none)) else (if id<474 then (if id=472 then some ⟨p472,valid472⟩ else none) else (if id<475 then (if id=474 then some ⟨p474,valid474⟩ else none) else (if id=475 then some ⟨p475,valid475⟩ else none))))))) else (if id<526 then (if id<505 then (if id<484 then (if id<480 then (if id<478 then (if id=476 then some ⟨p476,valid476⟩ else none) else (if id=478 then some ⟨p478,valid478⟩ else none)) else (if id<482 then (if id=480 then some ⟨p480,valid480⟩ else none) else (if id=482 then some ⟨p482,valid482⟩ else none))) else (if id<497 then (if id<485 then (if id=484 then some ⟨p484,valid484⟩ else none) else (if id=485 then some ⟨p485,valid485⟩ else none)) else (if id<503 then (if id=497 then some ⟨p497,valid497⟩ else none) else (if id<504 then (if id=503 then some ⟨p503,valid503⟩ else none) else (if id=504 then some ⟨p504,valid504⟩ else none))))) else (if id<517 then (if id<507 then (if id<506 then (if id=505 then some ⟨p505,valid505⟩ else none) else (if id=506 then some ⟨p506,valid506⟩ else none)) else (if id<509 then (if id=507 then some ⟨p507,valid507⟩ else none) else (if id<511 then (if id=509 then some ⟨p509,valid509⟩ else none) else (if id=511 then some ⟨p511,valid511⟩ else none)))) else (if id<521 then (if id<519 then (if id=517 then some ⟨p517,valid517⟩ else none) else (if id=519 then some ⟨p519,valid519⟩ else none)) else (if id<523 then (if id=521 then some ⟨p521,valid521⟩ else none) else (if id<524 then (if id=523 then some ⟨p523,valid523⟩ else none) else (if id=524 then some ⟨p524,valid524⟩ else none)))))) else (if id<548 then (if id<531 then (if id<528 then (if id<527 then (if id=526 then some ⟨p526,valid526⟩ else none) else (if id=527 then some ⟨p527,valid527⟩ else none)) else (if id<529 then (if id=528 then some ⟨p528,valid528⟩ else none) else (if id<530 then (if id=529 then some ⟨p529,valid529⟩ else none) else (if id=530 then some ⟨p530,valid530⟩ else none)))) else (if id<539 then (if id<535 then (if id=531 then some ⟨p531,valid531⟩ else none) else (if id=535 then some ⟨p535,valid535⟩ else none)) else (if id<544 then (if id=539 then some ⟨p539,valid539⟩ else none) else (if id<546 then (if id=544 then some ⟨p544,valid544⟩ else none) else (if id=546 then some ⟨p546,valid546⟩ else none))))) else (if id<559 then (if id<553 then (if id<550 then (if id=548 then some ⟨p548,valid548⟩ else none) else (if id=550 then some ⟨p550,valid550⟩ else none)) else (if id<555 then (if id=553 then some ⟨p553,valid553⟩ else none) else (if id<557 then (if id=555 then some ⟨p555,valid555⟩ else none) else (if id=557 then some ⟨p557,valid557⟩ else none)))) else (if id<568 then (if id<566 then (if id=559 then some ⟨p559,valid559⟩ else none) else (if id=566 then some ⟨p566,valid566⟩ else none)) else (if id<578 then (if id=568 then some ⟨p568,valid568⟩ else none) else (if id<579 then (if id=578 then some ⟨p578,valid578⟩ else none) else (if id=579 then some ⟨p579,valid579⟩ else none)))))))) else (if id<695 then (if id<627 then (if id<599 then (if id<586 then (if id<583 then (if id<581 then (if id=580 then some ⟨p580,valid580⟩ else none) else (if id=581 then some ⟨p581,valid581⟩ else none)) else (if id<584 then (if id=583 then some ⟨p583,valid583⟩ else none) else (if id=584 then some ⟨p584,valid584⟩ else none))) else (if id<590 then (if id<588 then (if id=586 then some ⟨p586,valid586⟩ else none) else (if id=588 then some ⟨p588,valid588⟩ else none)) else (if id<594 then (if id=590 then some ⟨p590,valid590⟩ else none) else (if id<597 then (if id=594 then some ⟨p594,valid594⟩ else none) else (if id=597 then some ⟨p597,valid597⟩ else none))))) else (if id<608 then (if id<602 then (if id<600 then (if id=599 then some ⟨p599,valid599⟩ else none) else (if id=600 then some ⟨p600,valid600⟩ else none)) else (if id<604 then (if id=602 then some ⟨p602,valid602⟩ else none) else (if id<606 then (if id=604 then some ⟨p604,valid604⟩ else none) else (if id=606 then some ⟨p606,valid606⟩ else none)))) else (if id<618 then (if id<615 then (if id=608 then some ⟨p608,valid608⟩ else none) else (if id=615 then some ⟨p615,valid615⟩ else none)) else (if id<621 then (if id=618 then some ⟨p618,valid618⟩ else none) else (if id<624 then (if id=621 then some ⟨p621,valid621⟩ else none) else (if id=624 then some ⟨p624,valid624⟩ else none)))))) else (if id<659 then (if id<643 then (if id<633 then (if id<630 then (if id=627 then some ⟨p627,valid627⟩ else none) else (if id=630 then some ⟨p630,valid630⟩ else none)) else (if id<636 then (if id=633 then some ⟨p633,valid633⟩ else none) else (if id<640 then (if id=636 then some ⟨p636,valid636⟩ else none) else (if id=640 then some ⟨p640,valid640⟩ else none)))) else (if id<649 then (if id<646 then (if id=643 then some ⟨p643,valid643⟩ else none) else (if id=646 then some ⟨p646,valid646⟩ else none)) else (if id<654 then (if id=649 then some ⟨p649,valid649⟩ else none) else (if id<655 then (if id=654 then some ⟨p654,valid654⟩ else none) else (if id=655 then some ⟨p655,valid655⟩ else none))))) else (if id<686 then (if id<674 then (if id<662 then (if id=659 then some ⟨p659,valid659⟩ else none) else (if id=662 then some ⟨p662,valid662⟩ else none)) else (if id<677 then (if id=674 then some ⟨p674,valid674⟩ else none) else (if id<681 then (if id=677 then some ⟨p677,valid677⟩ else none) else (if id=681 then some ⟨p681,valid681⟩ else none)))) else (if id<690 then (if id<688 then (if id=686 then some ⟨p686,valid686⟩ else none) else (if id=688 then some ⟨p688,valid688⟩ else none)) else (if id<692 then (if id=690 then some ⟨p690,valid690⟩ else none) else (if id<693 then (if id=692 then some ⟨p692,valid692⟩ else none) else (if id=693 then some ⟨p693,valid693⟩ else none))))))) else (if id<797 then (if id<722 then (if id<707 then (if id<699 then (if id<697 then (if id=695 then some ⟨p695,valid695⟩ else none) else (if id=697 then some ⟨p697,valid697⟩ else none)) else (if id<705 then (if id=699 then some ⟨p699,valid699⟩ else none) else (if id=705 then some ⟨p705,valid705⟩ else none))) else (if id<717 then (if id<715 then (if id=707 then some ⟨p707,valid707⟩ else none) else (if id=715 then some ⟨p715,valid715⟩ else none)) else (if id<719 then (if id=717 then some ⟨p717,valid717⟩ else none) else (if id<721 then (if id=719 then some ⟨p719,valid719⟩ else none) else (if id=721 then some ⟨p721,valid721⟩ else none))))) else (if id<783 then (if id<734 then (if id<724 then (if id=722 then some ⟨p722,valid722⟩ else none) else (if id=724 then some ⟨p724,valid724⟩ else none)) else (if id<736 then (if id=734 then some ⟨p734,valid734⟩ else none) else (if id<781 then (if id=736 then some ⟨p736,valid736⟩ else none) else (if id=781 then some ⟨p781,valid781⟩ else none)))) else (if id<788 then (if id<786 then (if id=783 then some ⟨p783,valid783⟩ else none) else (if id=786 then some ⟨p786,valid786⟩ else none)) else (if id<792 then (if id=788 then some ⟨p788,valid788⟩ else none) else (if id<794 then (if id=792 then some ⟨p792,valid792⟩ else none) else (if id=794 then some ⟨p794,valid794⟩ else none)))))) else (if id<835 then (if id<809 then (if id<803 then (if id<799 then (if id=797 then some ⟨p797,valid797⟩ else none) else (if id=799 then some ⟨p799,valid799⟩ else none)) else (if id<805 then (if id=803 then some ⟨p803,valid803⟩ else none) else (if id<807 then (if id=805 then some ⟨p805,valid805⟩ else none) else (if id=807 then some ⟨p807,valid807⟩ else none)))) else (if id<819 then (if id<817 then (if id=809 then some ⟨p809,valid809⟩ else none) else (if id=817 then some ⟨p817,valid817⟩ else none)) else (if id<821 then (if id=819 then some ⟨p819,valid819⟩ else none) else (if id<823 then (if id=821 then some ⟨p821,valid821⟩ else none) else (if id=823 then some ⟨p823,valid823⟩ else none))))) else (if id<850 then (if id<841 then (if id<837 then (if id=835 then some ⟨p835,valid835⟩ else none) else (if id=837 then some ⟨p837,valid837⟩ else none)) else (if id<843 then (if id=841 then some ⟨p841,valid841⟩ else none) else (if id<849 then (if id=843 then some ⟨p843,valid843⟩ else none) else (if id=849 then some ⟨p849,valid849⟩ else none)))) else (if id<852 then (if id<851 then (if id=850 then some ⟨p850,valid850⟩ else none) else (if id=851 then some ⟨p851,valid851⟩ else none)) else (if id<853 then (if id=852 then some ⟨p852,valid852⟩ else none) else (if id<854 then (if id=853 then some ⟨p853,valid853⟩ else none) else (if id=854 then some ⟨p854,valid854⟩ else none))))))))))⟩

open CriticalRayCertificate.DegreeSeven in
def critical : CriticalBank := fun id =>
  (if id<728 then (if id<593 then (if id<311 then (if id<291 then (if id<282 then (if id<261 then (if id=258 then some ⟨row258,CriticalRayCertificate.DegreeSeven.valid258⟩ else none) else (if id<264 then (if id=261 then some ⟨row261,CriticalRayCertificate.DegreeSeven.valid261⟩ else none) else (if id=264 then some ⟨row264,CriticalRayCertificate.DegreeSeven.valid264⟩ else none))) else (if id<285 then (if id=282 then some ⟨row282,CriticalRayCertificate.DegreeSeven.valid282⟩ else none) else (if id<288 then (if id=285 then some ⟨row285,CriticalRayCertificate.DegreeSeven.valid285⟩ else none) else (if id=288 then some ⟨row288,CriticalRayCertificate.DegreeSeven.valid288⟩ else none)))) else (if id<300 then (if id<294 then (if id=291 then some ⟨row291,CriticalRayCertificate.DegreeSeven.valid291⟩ else none) else (if id<297 then (if id=294 then some ⟨row294,CriticalRayCertificate.DegreeSeven.valid294⟩ else none) else (if id=297 then some ⟨row297,CriticalRayCertificate.DegreeSeven.valid297⟩ else none))) else (if id<303 then (if id=300 then some ⟨row300,CriticalRayCertificate.DegreeSeven.valid300⟩ else none) else (if id<308 then (if id=303 then some ⟨row303,CriticalRayCertificate.DegreeSeven.valid303⟩ else none) else (if id=308 then some ⟨row308,CriticalRayCertificate.DegreeSeven.valid308⟩ else none))))) else (if id<423 then (if id<320 then (if id<314 then (if id=311 then some ⟨row311,CriticalRayCertificate.DegreeSeven.valid311⟩ else none) else (if id<317 then (if id=314 then some ⟨row314,CriticalRayCertificate.DegreeSeven.valid314⟩ else none) else (if id=317 then some ⟨row317,CriticalRayCertificate.DegreeSeven.valid317⟩ else none))) else (if id<326 then (if id=320 then some ⟨row320,CriticalRayCertificate.DegreeSeven.valid320⟩ else none) else (if id<330 then (if id=326 then some ⟨row326,CriticalRayCertificate.DegreeSeven.valid326⟩ else none) else (if id=330 then some ⟨row330,CriticalRayCertificate.DegreeSeven.valid330⟩ else none)))) else (if id<571 then (if id<424 then (if id=423 then some ⟨row423,CriticalRayCertificate.DegreeSeven.valid423⟩ else none) else (if id<540 then (if id=424 then some ⟨row424,CriticalRayCertificate.DegreeSeven.valid424⟩ else none) else (if id=540 then some ⟨row540,CriticalRayCertificate.DegreeSeven.valid540⟩ else none))) else (if id<575 then (if id<573 then (if id=571 then some ⟨row571,CriticalRayCertificate.DegreeSeven.valid571⟩ else none) else (if id=573 then some ⟨row573,CriticalRayCertificate.DegreeSeven.valid573⟩ else none)) else (if id<592 then (if id=575 then some ⟨row575,CriticalRayCertificate.DegreeSeven.valid575⟩ else none) else (if id=592 then some ⟨row592,CriticalRayCertificate.DegreeSeven.valid592⟩ else none)))))) else (if id<701 then (if id<667 then (if id<613 then (if id<611 then (if id=593 then some ⟨row593,CriticalRayCertificate.DegreeSeven.valid593⟩ else none) else (if id<612 then (if id=611 then some ⟨row611,CriticalRayCertificate.DegreeSeven.valid611⟩ else none) else (if id=612 then some ⟨row612,CriticalRayCertificate.DegreeSeven.valid612⟩ else none))) else (if id<638 then (if id=613 then some ⟨row613,CriticalRayCertificate.DegreeSeven.valid613⟩ else none) else (if id<653 then (if id=638 then some ⟨row638,CriticalRayCertificate.DegreeSeven.valid638⟩ else none) else (if id=653 then some ⟨row653,CriticalRayCertificate.DegreeSeven.valid653⟩ else none)))) else (if id<672 then (if id<668 then (if id=667 then some ⟨row667,CriticalRayCertificate.DegreeSeven.valid667⟩ else none) else (if id<671 then (if id=668 then some ⟨row668,CriticalRayCertificate.DegreeSeven.valid668⟩ else none) else (if id=671 then some ⟨row671,CriticalRayCertificate.DegreeSeven.valid671⟩ else none))) else (if id<683 then (if id<682 then (if id=672 then some ⟨row672,CriticalRayCertificate.DegreeSeven.valid672⟩ else none) else (if id=682 then some ⟨row682,CriticalRayCertificate.DegreeSeven.valid682⟩ else none)) else (if id<684 then (if id=683 then some ⟨row683,CriticalRayCertificate.DegreeSeven.valid683⟩ else none) else (if id=684 then some ⟨row684,CriticalRayCertificate.DegreeSeven.valid684⟩ else none))))) else (if id<711 then (if id<704 then (if id<702 then (if id=701 then some ⟨row701,CriticalRayCertificate.DegreeSeven.valid701⟩ else none) else (if id<703 then (if id=702 then some ⟨row702,CriticalRayCertificate.DegreeSeven.valid702⟩ else none) else (if id=703 then some ⟨row703,CriticalRayCertificate.DegreeSeven.valid703⟩ else none))) else (if id<709 then (if id=704 then some ⟨row704,CriticalRayCertificate.DegreeSeven.valid704⟩ else none) else (if id<710 then (if id=709 then some ⟨row709,CriticalRayCertificate.DegreeSeven.valid709⟩ else none) else (if id=710 then some ⟨row710,CriticalRayCertificate.DegreeSeven.valid710⟩ else none)))) else (if id<716 then (if id<712 then (if id=711 then some ⟨row711,CriticalRayCertificate.DegreeSeven.valid711⟩ else none) else (if id<713 then (if id=712 then some ⟨row712,CriticalRayCertificate.DegreeSeven.valid712⟩ else none) else (if id=713 then some ⟨row713,CriticalRayCertificate.DegreeSeven.valid713⟩ else none))) else (if id<726 then (if id<720 then (if id=716 then some ⟨row716,CriticalRayCertificate.DegreeSeven.valid716⟩ else none) else (if id=720 then some ⟨row720,CriticalRayCertificate.DegreeSeven.valid720⟩ else none)) else (if id<727 then (if id=726 then some ⟨row726,CriticalRayCertificate.DegreeSeven.valid726⟩ else none) else (if id=727 then some ⟨row727,CriticalRayCertificate.DegreeSeven.valid727⟩ else none))))))) else (if id<793 then (if id<747 then (if id<738 then (if id<731 then (if id<729 then (if id=728 then some ⟨row728,CriticalRayCertificate.DegreeSeven.valid728⟩ else none) else (if id<730 then (if id=729 then some ⟨row729,CriticalRayCertificate.DegreeSeven.valid729⟩ else none) else (if id=730 then some ⟨row730,CriticalRayCertificate.DegreeSeven.valid730⟩ else none))) else (if id<732 then (if id=731 then some ⟨row731,CriticalRayCertificate.DegreeSeven.valid731⟩ else none) else (if id<737 then (if id=732 then some ⟨row732,CriticalRayCertificate.DegreeSeven.valid732⟩ else none) else (if id=737 then some ⟨row737,CriticalRayCertificate.DegreeSeven.valid737⟩ else none)))) else (if id<743 then (if id<740 then (if id=738 then some ⟨row738,CriticalRayCertificate.DegreeSeven.valid738⟩ else none) else (if id<741 then (if id=740 then some ⟨row740,CriticalRayCertificate.DegreeSeven.valid740⟩ else none) else (if id=741 then some ⟨row741,CriticalRayCertificate.DegreeSeven.valid741⟩ else none))) else (if id<745 then (if id<744 then (if id=743 then some ⟨row743,CriticalRayCertificate.DegreeSeven.valid743⟩ else none) else (if id=744 then some ⟨row744,CriticalRayCertificate.DegreeSeven.valid744⟩ else none)) else (if id<746 then (if id=745 then some ⟨row745,CriticalRayCertificate.DegreeSeven.valid745⟩ else none) else (if id=746 then some ⟨row746,CriticalRayCertificate.DegreeSeven.valid746⟩ else none))))) else (if id<773 then (if id<750 then (if id<748 then (if id=747 then some ⟨row747,CriticalRayCertificate.DegreeSeven.valid747⟩ else none) else (if id<749 then (if id=748 then some ⟨row748,CriticalRayCertificate.DegreeSeven.valid748⟩ else none) else (if id=749 then some ⟨row749,CriticalRayCertificate.DegreeSeven.valid749⟩ else none))) else (if id<768 then (if id=750 then some ⟨row750,CriticalRayCertificate.DegreeSeven.valid750⟩ else none) else (if id<772 then (if id=768 then some ⟨row768,CriticalRayCertificate.DegreeSeven.valid768⟩ else none) else (if id=772 then some ⟨row772,CriticalRayCertificate.DegreeSeven.valid772⟩ else none)))) else (if id<780 then (if id<778 then (if id=773 then some ⟨row773,CriticalRayCertificate.DegreeSeven.valid773⟩ else none) else (if id<779 then (if id=778 then some ⟨row778,CriticalRayCertificate.DegreeSeven.valid778⟩ else none) else (if id=779 then some ⟨row779,CriticalRayCertificate.DegreeSeven.valid779⟩ else none))) else (if id<789 then (if id<784 then (if id=780 then some ⟨row780,CriticalRayCertificate.DegreeSeven.valid780⟩ else none) else (if id=784 then some ⟨row784,CriticalRayCertificate.DegreeSeven.valid784⟩ else none)) else (if id<790 then (if id=789 then some ⟨row789,CriticalRayCertificate.DegreeSeven.valid789⟩ else none) else (if id=790 then some ⟨row790,CriticalRayCertificate.DegreeSeven.valid790⟩ else none)))))) else (if id<826 then (if id<811 then (if id<802 then (if id<798 then (if id=793 then some ⟨row793,CriticalRayCertificate.DegreeSeven.valid793⟩ else none) else (if id<801 then (if id=798 then some ⟨row798,CriticalRayCertificate.DegreeSeven.valid798⟩ else none) else (if id=801 then some ⟨row801,CriticalRayCertificate.DegreeSeven.valid801⟩ else none))) else (if id<806 then (if id=802 then some ⟨row802,CriticalRayCertificate.DegreeSeven.valid802⟩ else none) else (if id<810 then (if id=806 then some ⟨row806,CriticalRayCertificate.DegreeSeven.valid806⟩ else none) else (if id=810 then some ⟨row810,CriticalRayCertificate.DegreeSeven.valid810⟩ else none)))) else (if id<818 then (if id<814 then (if id=811 then some ⟨row811,CriticalRayCertificate.DegreeSeven.valid811⟩ else none) else (if id<815 then (if id=814 then some ⟨row814,CriticalRayCertificate.DegreeSeven.valid814⟩ else none) else (if id=815 then some ⟨row815,CriticalRayCertificate.DegreeSeven.valid815⟩ else none))) else (if id<824 then (if id<822 then (if id=818 then some ⟨row818,CriticalRayCertificate.DegreeSeven.valid818⟩ else none) else (if id=822 then some ⟨row822,CriticalRayCertificate.DegreeSeven.valid822⟩ else none)) else (if id<825 then (if id=824 then some ⟨row824,CriticalRayCertificate.DegreeSeven.valid824⟩ else none) else (if id=825 then some ⟨row825,CriticalRayCertificate.DegreeSeven.valid825⟩ else none))))) else (if id<834 then (if id<831 then (if id<828 then (if id=826 then some ⟨row826,CriticalRayCertificate.DegreeSeven.valid826⟩ else none) else (if id<830 then (if id=828 then some ⟨row828,CriticalRayCertificate.DegreeSeven.valid828⟩ else none) else (if id=830 then some ⟨row830,CriticalRayCertificate.DegreeSeven.valid830⟩ else none))) else (if id<832 then (if id=831 then some ⟨row831,CriticalRayCertificate.DegreeSeven.valid831⟩ else none) else (if id<833 then (if id=832 then some ⟨row832,CriticalRayCertificate.DegreeSeven.valid832⟩ else none) else (if id=833 then some ⟨row833,CriticalRayCertificate.DegreeSeven.valid833⟩ else none)))) else (if id<844 then (if id<839 then (if id=834 then some ⟨row834,CriticalRayCertificate.DegreeSeven.valid834⟩ else none) else (if id<842 then (if id=839 then some ⟨row839,CriticalRayCertificate.DegreeSeven.valid839⟩ else none) else (if id=842 then some ⟨row842,CriticalRayCertificate.DegreeSeven.valid842⟩ else none))) else (if id<847 then (if id<846 then (if id=844 then some ⟨row844,CriticalRayCertificate.DegreeSeven.valid844⟩ else none) else (if id=846 then some ⟨row846,CriticalRayCertificate.DegreeSeven.valid846⟩ else none)) else (if id<848 then (if id=847 then some ⟨row847,CriticalRayCertificate.DegreeSeven.valid847⟩ else none) else (if id=848 then some ⟨row848,CriticalRayCertificate.DegreeSeven.valid848⟩ else none))))))))

end Borcea.LowDegreeCover.SmallIndex7
