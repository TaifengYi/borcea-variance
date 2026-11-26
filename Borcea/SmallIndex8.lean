import Borcea.Degree8Ordinary.Table
import Borcea.CriticalRayDegreeEight
import Borcea.LowDegreeSupportPath

namespace Borcea.LowDegreeCover.SmallIndex8
open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem extract (id : ℕ) (p : TraceProfile)
    (h : (Degree8Ordinary.rawEntry id).map (fun r => r.p) = some p) : OrdinaryEvidence p Degree8Ordinary.domain := by
  cases e : Degree8Ordinary.rawEntry id with
  | none => simp [e] at h
  | some row =>
    have eq : row.p = p := by simpa [e] using h
    exact eq ▸ row.checked

private def p0 : TraceProfile := ⟨⟨11, 7, (10989/65536), (4865/16384), (16985/32768), (-3727638964/10000000000), ⟨(35/64), (19/32)⟩⟩, 0, 8, 6⟩
private theorem valid0 : OrdinaryEvidence p0 Degree8Ordinary.domain := extract 0 p0 rfl

private def p1 : TraceProfile := ⟨⟨11, 7, (11591/65536), (9987/32768), (8319/16384), (-3512416433/10000000000), ⟨(37/64), (5/8)⟩⟩, 0, 8, 6⟩
private theorem valid1 : OrdinaryEvidence p1 Degree8Ordinary.domain := extract 1 p1 rfl

private def p2 : TraceProfile := ⟨⟨11, 7, (6075/16384), (16583/65536), (3373/8192), (-1688902523/10000000000), ⟨(55/64), (29/32)⟩⟩, 0, 8, 6⟩
private theorem valid2 : OrdinaryEvidence p2 Degree8Ordinary.domain := extract 2 p2 rfl

private def p6 : TraceProfile := ⟨⟨11, 7, (3575/8192), (16699/65536), (23753/65536), (-659598812/10000000000), ⟨(65/64), (17/16)⟩⟩, 0, 8, 6⟩
private theorem valid6 : OrdinaryEvidence p6 Degree8Ordinary.domain := extract 6 p6 rfl

private def p11 : TraceProfile := ⟨⟨11, 7, (31611/65536), (16553/65536), (21685/65536), (36566678/10000000000), ⟨(9/8), (75/64)⟩⟩, 0, 8, 6⟩
private theorem valid11 : OrdinaryEvidence p11 Degree8Ordinary.domain := extract 11 p11 rfl

private def p12 : TraceProfile := ⟨⟨11, 7, (13999/65536), (21503/65536), (7613/16384), (-2629567419/10000000000), ⟨(45/64), (3/4)⟩⟩, 0, 8, 6⟩
private theorem valid12 : OrdinaryEvidence p12 Degree8Ordinary.domain := extract 12 p12 rfl

private def p13 : TraceProfile := ⟨⟨11, 7, (14601/65536), (2721/8192), (29747/65536), (-2405858854/10000000000), ⟨(47/64), (25/32)⟩⟩, 0, 8, 6⟩
private theorem valid13 : OrdinaryEvidence p13 Degree8Ordinary.domain := extract 13 p13 rfl

private def p16 : TraceProfile := ⟨⟨11, 7, (969/4096), (11043/32768), (28697/65536), (-2070547264/10000000000), ⟨(25/32), (53/64)⟩⟩, 0, 8, 6⟩
private theorem valid16 : OrdinaryEvidence p16 Degree8Ordinary.domain := extract 16 p16 rfl

private def p17 : TraceProfile := ⟨⟨11, 7, (6247/32768), (20643/65536), (32221/65536), (-3184618782/10000000000), ⟨(5/8), (43/64)⟩⟩, 0, 8, 6⟩
private theorem valid17 : OrdinaryEvidence p17 Degree8Ordinary.domain := extract 17 p17 rfl

private def p18 : TraceProfile := ⟨⟨11, 7, (1637/8192), (21023/65536), (15757/32768), (-2963696196/10000000000), ⟨(21/32), (45/64)⟩⟩, 0, 8, 6⟩
private theorem valid18 : OrdinaryEvidence p18 Degree8Ordinary.domain := extract 18 p18 rfl

private def p19 : TraceProfile := ⟨⟨11, 7, (8505/32768), (22435/65536), (3373/8192), (-1514190608/10000000000), ⟨(55/64), (29/32)⟩⟩, 0, 8, 6⟩
private theorem valid19 : OrdinaryEvidence p19 Degree8Ordinary.domain := extract 19 p19 rfl

private def p20 : TraceProfile := ⟨⟨11, 7, (4403/16384), (22519/65536), (26315/65536), (-1293457537/10000000000), ⟨(57/64), (15/16)⟩⟩, 0, 8, 6⟩
private theorem valid20 : OrdinaryEvidence p20 Degree8Ordinary.domain := extract 20 p20 rfl

private def p21 : TraceProfile := ⟨⟨11, 7, (32901/65536), (16449/65536), (20851/65536), (327900540/10000000000), ⟨(75/64), (39/32)⟩⟩, 0, 8, 6⟩
private theorem valid21 : OrdinaryEvidence p21 Degree8Ordinary.domain := extract 21 p21 rfl

private def p22 : TraceProfile := ⟨⟨11, 7, (33761/65536), (16369/65536), (20313/65536), (519553862/10000000000), ⟨(77/64), (5/4)⟩⟩, 0, 8, 6⟩
private theorem valid22 : OrdinaryEvidence p22 Degree8Ordinary.domain := extract 22 p22 rfl

private def p23 : TraceProfile := ⟨⟨11, 7, (5005/16384), (22593/65536), (23753/65536), (-427318923/10000000000), ⟨(65/64), (17/16)⟩⟩, 0, 8, 6⟩
private theorem valid23 : OrdinaryEvidence p23 Degree8Ordinary.domain := extract 23 p23 rfl

private def p24 : TraceProfile := ⟨⟨11, 7, (18515/65536), (353/1024), (25331/65536), (-965118047/10000000000), ⟨(15/16), (63/64)⟩⟩, 0, 8, 6⟩
private theorem valid24 : OrdinaryEvidence p24 Degree8Ordinary.domain := extract 24 p24 rfl

private def p25 : TraceProfile := ⟨⟨11, 7, (19117/65536), (22609/65536), (12345/32768), (-748558072/10000000000), ⟨(31/32), (65/64)⟩⟩, 0, 8, 6⟩
private theorem valid25 : OrdinaryEvidence p25 Degree8Ordinary.domain := extract 25 p25 rfl

private def p26 : TraceProfile := ⟨⟨11, 7, (10311/32768), (11279/32768), (23145/65536), (-205148305/10000000000), ⟨(67/64), (35/32)⟩⟩, 0, 8, 6⟩
private theorem valid26 : OrdinaryEvidence p26 Degree8Ordinary.domain := extract 26 p26 rfl

private def p27 : TraceProfile := ⟨⟨11, 7, (2559/8192), (2821/8192), (91/256), (-326055029/10000000000), ⟨(67/64), (69/64)⟩⟩, 0, 8, 6⟩
private theorem valid27 : OrdinaryEvidence p27 Degree8Ordinary.domain := extract 27 p27 rfl

private def p29 : TraceProfile := ⟨⟨11, 7, (20773/65536), (11273/32768), (22995/65536), (-220411014/10000000000), ⟨(17/16), (35/32)⟩⟩, 0, 8, 6⟩
private theorem valid29 : OrdinaryEvidence p29 Degree8Ordinary.domain := extract 29 p29 rfl

private def p31 : TraceProfile := ⟨⟨11, 7, (9935/32768), (22599/65536), (23907/65536), (-538949997/10000000000), ⟨(65/64), (67/64)⟩⟩, 0, 8, 6⟩
private theorem valid31 : OrdinaryEvidence p31 Degree8Ordinary.domain := extract 31 p31 rfl

private def p33 : TraceProfile := ⟨⟨11, 7, (20171/65536), (11293/32768), (1475/4096), (-432248184/10000000000), ⟨(33/32), (17/16)⟩⟩, 0, 8, 6⟩
private theorem valid33 : OrdinaryEvidence p33 Degree8Ordinary.domain := extract 33 p33 rfl

private def p35 : TraceProfile := ⟨⟨11, 7, (16343/32768), (4117/16384), (5247/16384), (228023303/10000000000), ⟨(75/64), (77/64)⟩⟩, 0, 8, 6⟩
private theorem valid35 : OrdinaryEvidence p35 Degree8Ordinary.domain := extract 35 p35 rfl

private def p37 : TraceProfile := ⟨⟨11, 7, (8279/16384), (8215/32768), (20715/65536), (324799794/10000000000), ⟨(19/16), (39/32)⟩⟩, 0, 8, 6⟩
private theorem valid37 : OrdinaryEvidence p37 Degree8Ordinary.domain := extract 37 p37 rfl

private def p39 : TraceProfile := ⟨⟨11, 7, (16773/32768), (8195/32768), (10223/32768), (420986771/10000000000), ⟨(77/64), (79/64)⟩⟩, 0, 8, 6⟩
private theorem valid39 : OrdinaryEvidence p39 Degree8Ordinary.domain := extract 39 p39 rfl

private def p41 : TraceProfile := ⟨⟨11, 7, (4247/8192), (4087/16384), (20181/65536), (516589866/10000000000), ⟨(39/32), (5/4)⟩⟩, 0, 8, 6⟩
private theorem valid41 : OrdinaryEvidence p41 Degree8Ordinary.domain := extract 41 p41 rfl

private def p43 : TraceProfile := ⟨⟨11, 7, (21375/65536), (22489/65536), (5601/16384), (-8381325/10000000000), ⟨(35/32), (9/8)⟩⟩, 0, 8, 6⟩
private theorem valid43 : OrdinaryEvidence p43 Degree8Ordinary.domain := extract 43 p43 rfl

private def p45 : TraceProfile := ⟨⟨11, 7, (5419/16384), (11227/32768), (11057/32768), (109181951/10000000000), ⟨(71/64), (73/64)⟩⟩, 0, 8, 6⟩
private theorem valid45 : OrdinaryEvidence p45 Degree8Ordinary.domain := extract 45 p45 rfl

private def p47 : TraceProfile := ⟨⟨11, 7, (21977/65536), (1401/4096), (21827/65536), (227371050/10000000000), ⟨(9/8), (37/32)⟩⟩, 0, 8, 6⟩
private theorem valid47 : OrdinaryEvidence p47 Degree8Ordinary.domain := extract 47 p47 rfl

private def p57 : TraceProfile := ⟨⟨11, 7, (11365/32768), (22305/65536), (21125/65536), (427120161/10000000000), ⟨(75/64), (19/16)⟩⟩, 0, 8, 6⟩
private theorem valid57 : OrdinaryEvidence p57 Degree8Ordinary.domain := extract 57 p57 rfl

private def p61 : TraceProfile := ⟨⟨11, 7, (33761/65536), (16369/65536), (20313/65536), (417975079/10000000000), ⟨(39/32), (79/64)⟩⟩, 0, 8, 6⟩
private theorem valid61 : OrdinaryEvidence p61 Degree8Ordinary.domain := extract 61 p61 rfl

private def p66 : TraceProfile := ⟨⟨11, 7, (10763/32768), (2809/8192), (11129/32768), (147643424/10000000000), ⟨(35/32), (73/64)⟩⟩, 0, 8, 6⟩
private theorem valid66 : OrdinaryEvidence p66 Degree8Ordinary.domain := extract 66 p66 rfl

private def p67 : TraceProfile := ⟨⟨11, 7, (1383/4096), (22395/65536), (21685/65536), (381764846/10000000000), ⟨(9/8), (75/64)⟩⟩, 0, 8, 6⟩
private theorem valid67 : OrdinaryEvidence p67 Degree8Ordinary.domain := extract 67 p67 rfl

private def p69 : TraceProfile := ⟨⟨11, 7, (11139/32768), (11187/32768), (21543/65536), (345559398/10000000000), ⟨(73/64), (75/64)⟩⟩, 0, 8, 6⟩
private theorem valid69 : OrdinaryEvidence p69 Degree8Ordinary.domain := extract 69 p69 rfl

private def p76 : TraceProfile := ⟨⟨11, 7, (22429/65536), (1397/4096), (21403/65536), (309062827/10000000000), ⟨(37/32), (75/64)⟩⟩, 0, 8, 6⟩
private theorem valid76 : OrdinaryEvidence p76 Degree8Ordinary.domain := extract 76 p76 rfl

private def p78 : TraceProfile := ⟨⟨11, 7, (34191/65536), (8163/32768), (20049/65536), (513863413/10000000000), ⟨(79/64), (5/4)⟩⟩, 0, 8, 6⟩
private theorem valid78 : OrdinaryEvidence p78 Degree8Ordinary.domain := extract 78 p78 rfl

private def p80 : TraceProfile := ⟨⟨11, 7, (23031/65536), (22255/65536), (20851/65536), (544715063/10000000000), ⟨(19/16), (77/64)⟩⟩, 0, 8, 6⟩
private theorem valid80 : OrdinaryEvidence p80 Degree8Ordinary.domain := extract 80 p80 rfl

private def p81 : TraceProfile := ⟨⟨11, 7, (34243/65536), (2567/8192), (24371/65536), (-841886281/10000000000), ⟨(151/128), (153/128)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid81 : OrdinaryEvidence p81 Degree8Ordinary.domain := extract 81 p81 rfl

private def p82 : TraceProfile := ⟨⟨11, 7, (34693/65536), (20489/65536), (12033/32768), (-734654143/10000000000), ⟨(153/128), (155/128)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid82 : OrdinaryEvidence p82 Degree8Ordinary.domain := extract 82 p82 rfl

private def p83 : TraceProfile := ⟨⟨11, 7, (17797/32768), (20387/65536), (23467/65536), (-522581637/10000000000), ⟨(157/128), (159/128)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid83 : OrdinaryEvidence p83 Degree8Ordinary.domain := extract 83 p83 rfl

private def p85 : TraceProfile := ⟨⟨11, 7, (4393/8192), (20439/65536), (23765/65536), (-628269260/10000000000), ⟨(155/128), (157/128)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid85 : OrdinaryEvidence p85 Degree8Ordinary.domain := extract 85 p85 rfl

private def p86 : TraceProfile := ⟨⟨11, 7, (35369/65536), (20413/65536), (369/1024), (-575328469/10000000000), ⟨(39/32), (79/64)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid86 : OrdinaryEvidence p86 Degree8Ordinary.domain := extract 86 p86 rfl

private def p87 : TraceProfile := ⟨⟨11, 7, (8955/16384), (2545/8192), (2915/8192), (-470137459/10000000000), ⟨(79/64), (5/4)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid87 : OrdinaryEvidence p87 Degree8Ordinary.domain := extract 87 p87 rfl

private def p91 : TraceProfile := ⟨⟨11, 7, (8053/32768), (5563/16384), (14003/32768), (-1847143243/10000000000), ⟨(13/16), (55/64)⟩⟩, 0, 8, 6⟩
private theorem valid91 : OrdinaryEvidence p91 Degree8Ordinary.domain := extract 91 p91 rfl

private def p92 : TraceProfile := ⟨⟨11, 7, (17461/65536), (22501/65536), (26481/65536), (-1410743126/10000000000), ⟨(57/64), (59/64)⟩⟩, 0, 8, 6⟩
private theorem valid92 : OrdinaryEvidence p92 Degree8Ordinary.domain := extract 92 p92 rfl

private def p93 : TraceProfile := ⟨⟨11, 7, (8881/32768), (22535/65536), (26149/65536), (-1300384063/10000000000), ⟨(29/32), (15/16)⟩⟩, 0, 8, 6⟩
private theorem valid93 : OrdinaryEvidence p93 Degree8Ordinary.domain := extract 93 p93 rfl

private def p95 : TraceProfile := ⟨⟨11, 7, (3989/16384), (11107/32768), (14089/32768), (-1967906904/10000000000), ⟨(13/16), (27/32)⟩⟩, 0, 8, 6⟩
private theorem valid95 : OrdinaryEvidence p95 Degree8Ordinary.domain := extract 95 p95 rfl

private def p96 : TraceProfile := ⟨⟨11, 7, (16257/65536), (22287/65536), (13917/32768), (-1855725158/10000000000), ⟨(53/64), (55/64)⟩⟩, 0, 8, 6⟩
private theorem valid96 : OrdinaryEvidence p96 Degree8Ordinary.domain := extract 96 p96 rfl

private def p99 : TraceProfile := ⟨⟨11, 7, (16859/65536), (11205/32768), (27153/65536), (-1632558569/10000000000), ⟨(55/64), (57/64)⟩⟩, 0, 8, 6⟩
private theorem valid99 : OrdinaryEvidence p99 Degree8Ordinary.domain := extract 99 p99 rfl

private def p101 : TraceProfile := ⟨⟨11, 7, (2145/8192), (22459/65536), (26815/65536), (-1521393011/10000000000), ⟨(7/8), (29/32)⟩⟩, 0, 8, 6⟩
private theorem valid101 : OrdinaryEvidence p101 Degree8Ordinary.domain := extract 101 p101 rfl

private def p104 : TraceProfile := ⟨⟨11, 7, (7677/32768), (22039/65536), (28871/65536), (-2191831820/10000000000), ⟨(25/32), (13/16)⟩⟩, 0, 8, 6⟩
private theorem valid104 : OrdinaryEvidence p104 Degree8Ordinary.domain := extract 104 p104 rfl

private def p105 : TraceProfile := ⟨⟨11, 7, (15655/65536), (22131/65536), (7131/16384), (-2079802607/10000000000), ⟨(51/64), (53/64)⟩⟩, 0, 8, 6⟩
private theorem valid105 : OrdinaryEvidence p105 Degree8Ordinary.domain := extract 105 p105 rfl

private def p115 : TraceProfile := ⟨⟨11, 7, (4591/16384), (2823/8192), (25493/65536), (-1080385466/10000000000), ⟨(15/16), (31/32)⟩⟩, 0, 8, 6⟩
private theorem valid115 : OrdinaryEvidence p115 Degree8Ordinary.domain := extract 115 p115 rfl

private def p117 : TraceProfile := ⟨⟨11, 7, (18665/65536), (22599/65536), (12585/32768), (-971133851/10000000000), ⟨(61/64), (63/64)⟩⟩, 0, 8, 6⟩
private theorem valid117 : OrdinaryEvidence p117 Degree8Ordinary.domain := extract 117 p117 rfl

private def p119 : TraceProfile := ⟨⟨11, 7, (18967/65536), (22607/65536), (24849/65536), (-862330918/10000000000), ⟨(31/32), 1⟩⟩, 0, 8, 6⟩
private theorem valid119 : OrdinaryEvidence p119 Degree8Ordinary.domain := extract 119 p119 rfl

private def p121 : TraceProfile := ⟨⟨11, 7, (4817/16384), (11305/32768), (6133/16384), (-754049327/10000000000), ⟨(63/64), (65/64)⟩⟩, 0, 8, 6⟩
private theorem valid121 : OrdinaryEvidence p121 Degree8Ordinary.domain := extract 121 p121 rfl

private def p129 : TraceProfile := ⟨⟨11, 7, (9107/32768), (11287/32768), (3207/8192), (-1196548560/10000000000), ⟨(15/16), (61/64)⟩⟩, 0, 8, 6⟩
private theorem valid129 : OrdinaryEvidence p129 Degree8Ordinary.domain := extract 129 p129 rfl

private def p134 : TraceProfile := ⟨⟨11, 7, (19719/65536), (5651/16384), (12031/32768), (-651265417/10000000000), ⟨(65/64), (33/32)⟩⟩, 0, 8, 6⟩
private theorem valid134 : OrdinaryEvidence p134 Degree8Ordinary.domain := extract 134 p134 rfl

private def p138 : TraceProfile := ⟨⟨11, 7, (5005/16384), (22593/65536), (23753/65536), (-543708776/10000000000), ⟨(33/32), (67/64)⟩⟩, 0, 8, 6⟩
private theorem valid138 : OrdinaryEvidence p138 Degree8Ordinary.domain := extract 138 p138 rfl

private def p140 : TraceProfile := ⟨⟨11, 7, (10311/32768), (11279/32768), (23145/65536), (-330381258/10000000000), ⟨(17/16), (69/64)⟩⟩, 0, 8, 6⟩
private theorem valid140 : OrdinaryEvidence p140 Degree8Ordinary.domain := extract 140 p140 rfl

private def p142 : TraceProfile := ⟨⟨11, 7, (20923/65536), (22533/65536), (11423/32768), (-224501471/10000000000), ⟨(69/64), (35/32)⟩⟩, 0, 8, 6⟩
private theorem valid142 : OrdinaryEvidence p142 Degree8Ordinary.domain := extract 142 p142 rfl

private def p144 : TraceProfile := ⟨⟨11, 7, (18515/65536), (353/1024), (25331/65536), (-1086680284/10000000000), ⟨(61/64), (31/32)⟩⟩, 0, 8, 6⟩
private theorem valid144 : OrdinaryEvidence p144 Degree8Ordinary.domain := extract 144 p144 rfl

private def p148 : TraceProfile := ⟨⟨11, 7, (9709/32768), (22609/65536), (24375/65536), (-759335137/10000000000), ⟨1, (65/64)⟩⟩, 0, 8, 6⟩
private theorem valid148 : OrdinaryEvidence p148 Degree8Ordinary.domain := extract 148 p148 rfl

private def p150 : TraceProfile := ⟨⟨11, 7, (19117/65536), (22609/65536), (12345/32768), (-867896771/10000000000), ⟨(63/64), 1⟩⟩, 0, 8, 6⟩
private theorem valid150 : OrdinaryEvidence p150 Degree8Ordinary.domain := extract 150 p150 rfl

private def p152 : TraceProfile := ⟨⟨11, 7, (7209/16384), (8061/32768), (5687/16384), (-1221552782/10000000000), ⟨(127/128), (129/128)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid152 : OrdinaryEvidence p152 Degree8Ordinary.domain := extract 152 p152 rfl

private def p153 : TraceProfile := ⟨⟨11, 7, (31089/65536), (10391/32768), (26607/65536), (-1613786854/10000000000), ⟨(137/128), (139/128)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid153 : OrdinaryEvidence p153 Degree8Ordinary.domain := extract 153 p153 rfl

private def p154 : TraceProfile := ⟨⟨11, 7, (15319/32768), (10401/32768), (26941/65536), (-1727015924/10000000000), ⟨(135/128), (137/128)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid154 : OrdinaryEvidence p154 Degree8Ordinary.domain := extract 154 p154 rfl

private def p155 : TraceProfile := ⟨⟨11, 7, (30863/65536), (2599/8192), (26773/65536), (-1670197789/10000000000), ⟨(17/16), (69/64)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid155 : OrdinaryEvidence p155 Degree8Ordinary.domain := extract 155 p155 rfl

private def p156 : TraceProfile := ⟨⟨11, 7, (15657/32768), (10385/32768), (26441/65536), (-1557330838/10000000000), ⟨(69/64), (35/32)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid156 : OrdinaryEvidence p156 Degree8Ordinary.domain := extract 156 p156 rfl

private def p157 : TraceProfile := ⟨⟨11, 7, (29737/65536), (20831/65536), (13809/32768), (-1955743663/10000000000), ⟨(131/128), (133/128)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid157 : OrdinaryEvidence p157 Degree8Ordinary.domain := extract 157 p157 rfl

private def p158 : TraceProfile := ⟨⟨11, 7, (7547/16384), (20819/65536), (13639/32768), (-1841091886/10000000000), ⟨(133/128), (135/128)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid158 : OrdinaryEvidence p158 Degree8Ordinary.domain := extract 158 p158 rfl

private def p159 : TraceProfile := ⟨⟨11, 7, (3689/8192), (20835/65536), (27789/65536), (-2013352401/10000000000), ⟨(65/64), (33/32)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid159 : OrdinaryEvidence p159 Degree8Ordinary.domain := extract 159 p159 rfl

private def p162 : TraceProfile := ⟨⟨11, 7, (10763/32768), (2809/8192), (11129/32768), (-14673533/10000000000), ⟨(71/64), (9/8)⟩⟩, 0, 8, 6⟩
private theorem valid162 : OrdinaryEvidence p162 Degree8Ordinary.domain := extract 162 p162 rfl

private def p164 : TraceProfile := ⟨⟨11, 7, (2653/8192), (22505/65536), (11275/32768), (-119275072/10000000000), ⟨(35/32), (71/64)⟩⟩, 0, 8, 6⟩
private theorem valid164 : OrdinaryEvidence p164 Degree8Ordinary.domain := extract 164 p164 rfl

private def p166 : TraceProfile := ⟨⟨11, 7, (1383/4096), (22395/65536), (21685/65536), (192884638/10000000000), ⟨(73/64), (37/32)⟩⟩, 0, 8, 6⟩
private theorem valid166 : OrdinaryEvidence p166 Degree8Ordinary.domain := extract 166 p166 rfl

private def p168 : TraceProfile := ⟨⟨11, 7, (33341/65536), (20623/65536), (781/2048), (-1058567810/10000000000), ⟨(147/128), (149/128)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid168 : OrdinaryEvidence p168 Degree8Ordinary.domain := extract 168 p168 rfl

private def p169 : TraceProfile := ⟨⟨11, 7, (32891/65536), (20661/65536), (6327/16384), (-1168052419/10000000000), ⟨(145/128), (147/128)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid169 : OrdinaryEvidence p169 Degree8Ordinary.domain := extract 169 p169 rfl

private def p170 : TraceProfile := ⟨⟨11, 7, (4055/8192), (20697/65536), (25627/65536), (-1278300923/10000000000), ⟨(143/128), (145/128)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid170 : OrdinaryEvidence p170 Degree8Ordinary.domain := extract 170 p170 rfl

private def p171 : TraceProfile := ⟨⟨11, 7, (15995/32768), (20729/65536), (12975/32768), (-1389380610/10000000000), ⟨(141/128), (143/128)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid171 : OrdinaryEvidence p171 Degree8Ordinary.domain := extract 171 p171 rfl

private def p172 : TraceProfile := ⟨⟨11, 7, (33567/65536), (10301/32768), (24835/65536), (-1004101373/10000000000), ⟨(37/32), (75/64)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid172 : OrdinaryEvidence p172 Degree8Ordinary.domain := extract 172 p172 rfl

private def p173 : TraceProfile := ⟨⟨11, 7, (8279/16384), (10321/32768), (25149/65536), (-1113142629/10000000000), ⟨(73/64), (37/32)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid173 : OrdinaryEvidence p173 Degree8Ordinary.domain := extract 173 p173 rfl

private def p174 : TraceProfile := ⟨⟨11, 7, (8617/16384), (20513/65536), (12109/32768), (-788185228/10000000000), ⟨(19/16), (77/64)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid174 : OrdinaryEvidence p174 Degree8Ordinary.domain := extract 174 p174 rfl

private def p175 : TraceProfile := ⟨⟨11, 7, (34017/65536), (20559/65536), (24525/65536), (-895766483/10000000000), ⟨(75/64), (19/16)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid175 : OrdinaryEvidence p175 Degree8Ordinary.domain := extract 175 p175 rfl

private def p187 : TraceProfile := ⟨⟨11, 7, (7941/16384), (20743/65536), (26113/65536), (-1445070713/10000000000), ⟨(35/32), (71/64)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid187 : OrdinaryEvidence p187 Degree8Ordinary.domain := extract 187 p187 rfl

private def p188 : TraceProfile := ⟨⟨11, 7, (32215/65536), (20713/65536), (6447/16384), (-1333700140/10000000000), ⟨(71/64), (9/8)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid188 : OrdinaryEvidence p188 Degree8Ordinary.domain := extract 188 p188 rfl

private def p197 : TraceProfile := ⟨⟨11, 7, (14981/32768), (20825/65536), (27447/65536), (-1898188641/10000000000), ⟨(33/32), (67/64)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid197 : OrdinaryEvidence p197 Degree8Ordinary.domain := extract 197 p197 rfl

private def p201 : TraceProfile := ⟨⟨11, 7, (29061/65536), (16121/65536), (1413/4096), (-1167478950/10000000000), ⟨1, (65/64)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid201 : OrdinaryEvidence p201 Degree8Ordinary.domain := extract 201 p201 rfl

private def p236 : TraceProfile := ⟨⟨11, 7, (4919/8192), (7849/32768), (17157/65536), (1712807718/10000000000), ⟨(45/32), (93/64)⟩⟩, 0, 8, 6⟩
private theorem valid236 : OrdinaryEvidence p236 Degree8Ordinary.domain := extract 236 p236 rfl

private def p237 : TraceProfile := ⟨⟨11, 7, (10053/16384), (15579/65536), (8361/32768), (1888345966/10000000000), ⟨(23/16), (95/64)⟩⟩, 0, 8, 6⟩
private theorem valid237 : OrdinaryEvidence p237 Degree8Ordinary.domain := extract 237 p237 rfl

private def p238 : TraceProfile := ⟨⟨11, 7, (41503/65536), (15395/65536), (16093/65536), (2239627720/10000000000), ⟨(95/64), (49/32)⟩⟩, 0, 8, 6⟩
private theorem valid238 : OrdinaryEvidence p238 Degree8Ordinary.domain := extract 238 p238 rfl

private def p253 : TraceProfile := ⟨⟨11, 7, (40191/65536), (17627/65536), (12061/65536), (5278399768/10000000000), ⟨(33/16), (135/64)⟩⟩, 0, 8, 6⟩
private theorem valid253 : OrdinaryEvidence p253 Degree8Ordinary.domain := extract 253 p253 rfl

private def p255 : TraceProfile := ⟨⟨11, 7, (1303/2048), (17219/65536), (11405/65536), (5622243982/10000000000), ⟨(137/64), (35/16)⟩⟩, 0, 8, 6⟩
private theorem valid255 : OrdinaryEvidence p255 Degree8Ordinary.domain := extract 255 p255 rfl

private def p261 : TraceProfile := ⟨⟨11, 7, (44305/65536), (8031/32768), (9707/65536), (6690788210/10000000000), ⟨(19/8), (155/64)⟩⟩, 0, 8, 6⟩
private theorem valid261 : OrdinaryEvidence p261 Degree8Ordinary.domain := extract 261 p261 rfl

private def p264 : TraceProfile := ⟨⟨11, 7, (24009/65536), (10201/32768), (15107/65536), (3395796277/10000000000), ⟨(25/16), (103/64)⟩⟩, 0, 8, 6⟩
private theorem valid264 : OrdinaryEvidence p264 Degree8Ordinary.domain := extract 264 p264 rfl

private def p265 : TraceProfile := ⟨⟨11, 7, (12241/32768), (5057/16384), (14733/65536), (3566951312/10000000000), ⟨(51/32), (105/64)⟩⟩, 0, 8, 6⟩
private theorem valid265 : OrdinaryEvidence p265 Degree8Ordinary.domain := extract 265 p265 rfl

private def p266 : TraceProfile := ⟨⟨11, 7, (3149/8192), (19965/65536), (14193/65536), (3819195561/10000000000), ⟨(105/64), (27/16)⟩⟩, 0, 8, 6⟩
private theorem valid266 : OrdinaryEvidence p266 Degree8Ordinary.domain := extract 266 p266 rfl

private def p267 : TraceProfile := ⟨⟨11, 7, (25665/65536), (4947/16384), (13847/65536), (3984618401/10000000000), ⟨(107/64), (55/32)⟩⟩, 0, 8, 6⟩
private theorem valid267 : OrdinaryEvidence p267 Degree8Ordinary.domain := extract 267 p267 rfl

private def p271 : TraceProfile := ⟨⟨11, 7, (71447/65536), (22145/65536), (14817/65536), (1242209541/10000000000), ⟨(55/32), (223/128)⟩⟩, 0, 8, 6⟩
private theorem valid271 : OrdinaryEvidence p271 Degree8Ordinary.domain := extract 271 p271 rfl

private def p274 : TraceProfile := ⟨⟨11, 7, (18023/16384), (22045/65536), (14637/65536), (1280188249/10000000000), ⟨(111/64), (225/128)⟩⟩, 0, 8, 6⟩
private theorem valid274 : OrdinaryEvidence p274 Degree8Ordinary.domain := extract 274 p274 rfl

private def p277 : TraceProfile := ⟨⟨11, 7, (18265/16384), (21895/65536), (14373/65536), (1341141136/10000000000), ⟨(225/128), (57/32)⟩⟩, 0, 8, 6⟩
private theorem valid277 : OrdinaryEvidence p277 Degree8Ordinary.domain := extract 277 p277 rfl

private def p280 : TraceProfile := ⟨⟨11, 7, (73705/65536), (5449/16384), (1775/8192), (1384782500/10000000000), ⟨(227/128), (115/64)⟩⟩, 0, 8, 6⟩
private theorem valid280 : OrdinaryEvidence p280 Degree8Ordinary.domain := extract 280 p280 rfl

private def p282 : TraceProfile := ⟨⟨11, 7, (26375/65536), (19523/65536), (13347/65536), (4228527338/10000000000), ⟨(55/32), (113/64)⟩⟩, 0, 8, 6⟩
private theorem valid282 : OrdinaryEvidence p282 Degree8Ordinary.domain := extract 282 p282 rfl

private def p285 : TraceProfile := ⟨⟨11, 7, (839/2048), (19347/65536), (6513/32768), (4388340747/10000000000), ⟨(7/4), (115/64)⟩⟩, 0, 8, 6⟩
private theorem valid285 : OrdinaryEvidence p285 Degree8Ordinary.domain := extract 285 p285 rfl

private def p289 : TraceProfile := ⟨⟨11, 7, (74673/65536), (10823/32768), (13945/65536), (1488304239/10000000000), ⟨(115/64), (233/128)⟩⟩, 0, 8, 6⟩
private theorem valid289 : OrdinaryEvidence p289 Degree8Ordinary.domain := extract 289 p289 rfl

private def p292 : TraceProfile := ⟨⟨11, 7, (37659/32768), (21547/65536), (13779/65536), (1561958592/10000000000), ⟨(29/16), (235/128)⟩⟩, 0, 8, 6⟩
private theorem valid292 : OrdinaryEvidence p292 Degree8Ordinary.domain := extract 292 p292 rfl

private def p297 : TraceProfile := ⟨⟨11, 7, (76285/65536), (10699/32768), (6767/32768), (1671723815/10000000000), ⟨(235/128), (119/64)⟩⟩, 0, 8, 6⟩
private theorem valid297 : OrdinaryEvidence p297 Degree8Ordinary.domain := extract 297 p297 rfl

private def p300 : TraceProfile := ⟨⟨11, 7, (76931/65536), (21299/65536), (6687/32768), (1744285881/10000000000), ⟨(237/128), (15/8)⟩⟩, 0, 8, 6⟩
private theorem valid300 : OrdinaryEvidence p300 Degree8Ordinary.domain := extract 300 p300 rfl

private def p305 : TraceProfile := ⟨⟨11, 7, (9521/16384), (2277/8192), (13065/65536), (4778638562/10000000000), ⟨(125/64), 2⟩⟩, 0, 8, 6⟩
private theorem valid305 : OrdinaryEvidence p305 Degree8Ordinary.domain := extract 305 p305 rfl

private def p309 : TraceProfile := ⟨⟨11, 7, (38949/32768), (661/2048), (6569/32768), (1852309356/10000000000), ⟨(15/8), (243/128)⟩⟩, 0, 8, 6⟩
private theorem valid309 : OrdinaryEvidence p309 Degree8Ordinary.domain := extract 309 p309 rfl

private def p312 : TraceProfile := ⟨⟨11, 7, (78543/65536), (21053/65536), (1623/8192), (1923885601/10000000000), ⟨(121/64), (245/128)⟩⟩, 0, 8, 6⟩
private theorem valid312 : OrdinaryEvidence p312 Degree8Ordinary.domain := extract 312 p312 rfl

private def p315 : TraceProfile := ⟨⟨11, 7, (79511/65536), (20907/65536), (12757/65536), (2030256722/10000000000), ⟨(245/128), (31/16)⟩⟩, 0, 8, 6⟩
private theorem valid315 : OrdinaryEvidence p315 Degree8Ordinary.domain := extract 315 p315 rfl

private def p318 : TraceProfile := ⟨⟨11, 7, (20039/16384), (20809/65536), (12609/65536), (2100701226/10000000000), ⟨(247/128), (125/64)⟩⟩, 0, 8, 6⟩
private theorem valid318 : OrdinaryEvidence p318 Degree8Ordinary.domain := extract 318 p318 rfl

private def p321 : TraceProfile := ⟨⟨11, 7, (20281/16384), (2583/8192), (12391/65536), (2205510508/10000000000), ⟨(125/64), (253/128)⟩⟩, 0, 8, 6⟩
private theorem valid321 : OrdinaryEvidence p321 Degree8Ordinary.domain := extract 321 p321 rfl

private def p324 : TraceProfile := ⟨⟨11, 7, (81769/65536), (20567/65536), (1531/8192), (2274945126/10000000000), ⟨(63/32), (255/128)⟩⟩, 0, 8, 6⟩
private theorem valid324 : OrdinaryEvidence p324 Degree8Ordinary.domain := extract 324 p324 rfl

private def p327 : TraceProfile := ⟨⟨11, 7, (82737/65536), (20423/65536), (6019/32768), (2378239479/10000000000), ⟨(255/128), (129/64)⟩⟩, 0, 8, 6⟩
private theorem valid327 : OrdinaryEvidence p327 Degree8Ordinary.domain := extract 327 p327 rfl

private def p330 : TraceProfile := ⟨⟨11, 7, (41691/32768), (2541/8192), (2975/16384), (2446586546/10000000000), ⟨(257/128), (65/32)⟩⟩, 0, 8, 6⟩
private theorem valid330 : OrdinaryEvidence p330 Degree8Ordinary.domain := extract 330 p330 rfl

private def p333 : TraceProfile := ⟨⟨11, 7, (87575/65536), (19717/65536), (691/4096), (2881416469/10000000000), ⟨(135/64), (273/128)⟩⟩, 0, 8, 6⟩
private theorem valid333 : OrdinaryEvidence p333 Degree8Ordinary.domain := extract 333 p333 rfl

private def p336 : TraceProfile := ⟨⟨11, 7, (22055/16384), (19625/65536), (10933/65536), (2946885889/10000000000), ⟨(17/8), (275/128)⟩⟩, 0, 8, 6⟩
private theorem valid336 : OrdinaryEvidence p336 Degree8Ordinary.domain := extract 336 p336 rfl

private def p342 : TraceProfile := ⟨⟨11, 7, (89833/65536), (19397/65536), (5317/32768), (3108856008/10000000000), ⟨(277/128), (35/16)⟩⟩, 0, 8, 6⟩
private theorem valid342 : OrdinaryEvidence p342 Degree8Ordinary.domain := extract 342 p342 rfl

private def p345 : TraceProfile := ⟨⟨11, 7, (84349/65536), (20185/65536), (5849/32768), (2548456881/10000000000), ⟨(65/32), (263/128)⟩⟩, 0, 8, 6⟩
private theorem valid345 : OrdinaryEvidence p345 Degree8Ordinary.domain := extract 345 p345 rfl

private def p348 : TraceProfile := ⟨⟨11, 7, (84995/65536), (20091/65536), (5783/32768), (2615715687/10000000000), ⟨(131/64), (265/128)⟩⟩, 0, 8, 6⟩
private theorem valid348 : OrdinaryEvidence p348 Degree8Ordinary.domain := extract 348 p348 rfl

private def p351 : TraceProfile := ⟨⟨11, 7, (42981/32768), (9975/32768), (11371/65536), (2716095779/10000000000), ⟨(265/128), (67/32)⟩⟩, 0, 8, 6⟩
private theorem valid351 : OrdinaryEvidence p351 Degree8Ordinary.domain := extract 351 p351 rfl

private def p358 : TraceProfile := ⟨⟨11, 7, (43707/32768), (3037/8192), (13103/65536), (2328558143/10000000000), ⟨(135/64), (17/8)⟩⟩, 0, 8, 6⟩
private theorem valid358 : OrdinaryEvidence p358 Degree8Ordinary.domain := extract 358 p358 rfl

private def p360 : TraceProfile := ⟨⟨11, 7, (10967/8192), (24239/65536), (6515/32768), (2360747665/10000000000), ⟨(271/128), (273/128)⟩⟩, 0, 8, 6⟩
private theorem valid360 : OrdinaryEvidence p360 Degree8Ordinary.domain := extract 360 p360 rfl

private def p362 : TraceProfile := ⟨⟨11, 7, (88059/65536), (12091/32768), (12957/65536), (2394615737/10000000000), ⟨(17/8), (137/64)⟩⟩, 0, 8, 6⟩
private theorem valid362 : OrdinaryEvidence p362 Degree8Ordinary.domain := extract 362 p362 rfl

private def p364 : TraceProfile := ⟨⟨11, 7, (88381/65536), (12063/32768), (12885/65536), (2428454075/10000000000), ⟨(273/128), (275/128)⟩⟩, 0, 8, 6⟩
private theorem valid364 : OrdinaryEvidence p364 Degree8Ordinary.domain := extract 364 p364 rfl

private def p365 : TraceProfile := ⟨⟨11, 7, (89027/65536), (24013/65536), (12743/65536), (2495989979/10000000000), ⟨(275/128), (277/128)⟩⟩, 0, 8, 6⟩
private theorem valid365 : OrdinaryEvidence p365 Degree8Ordinary.domain := extract 365 p365 rfl

private def p367 : TraceProfile := ⟨⟨11, 7, (89349/65536), (23957/65536), (12673/65536), (2529812561/10000000000), ⟨(69/32), (139/64)⟩⟩, 0, 8, 6⟩
private theorem valid367 : OrdinaryEvidence p367 Degree8Ordinary.domain := extract 367 p367 rfl

private def p369 : TraceProfile := ⟨⟨11, 7, (11209/8192), (23901/65536), (12603/65536), (2563654894/10000000000), ⟨(277/128), (279/128)⟩⟩, 0, 8, 6⟩
private theorem valid369 : OrdinaryEvidence p369 Degree8Ordinary.domain := extract 369 p369 rfl

private def p371 : TraceProfile := ⟨⟨11, 7, (44997/32768), (23845/65536), (12533/65536), (2597781050/10000000000), ⟨(139/64), (35/16)⟩⟩, 0, 8, 6⟩
private theorem valid371 : OrdinaryEvidence p371 Degree8Ordinary.domain := extract 371 p371 rfl

private def p376 : TraceProfile := ⟨⟨11, 7, (100477/65536), (11059/32768), (8915/65536), (3739225609/10000000000), ⟨(155/64), (313/128)⟩⟩, 0, 8, 6⟩
private theorem valid376 : OrdinaryEvidence p376 Degree8Ordinary.domain := extract 376 p376 rfl

private def p379 : TraceProfile := ⟨⟨11, 7, (101123/65536), (22017/65536), (1103/8192), (3797380276/10000000000), ⟨(39/16), (315/128)⟩⟩, 0, 8, 6⟩
private theorem valid379 : OrdinaryEvidence p379 Degree8Ordinary.domain := extract 379 p379 rfl

private def p382 : TraceProfile := ⟨⟨11, 7, (51045/32768), (5467/16384), (8689/65536), (3880583596/10000000000), ⟨(315/128), (159/64)⟩⟩, 0, 8, 6⟩
private theorem valid382 : OrdinaryEvidence p382 Degree8Ordinary.domain := extract 382 p382 rfl

private def p385 : TraceProfile := ⟨⟨11, 7, (102735/65536), (21769/65536), (1075/8192), (3937364423/10000000000), ⟨(317/128), (5/2)⟩⟩, 0, 8, 6⟩
private theorem valid385 : OrdinaryEvidence p385 Degree8Ordinary.domain := extract 385 p385 rfl

private def p388 : TraceProfile := ⟨⟨11, 7, (90801/65536), (11853/32768), (2615/16384), (2980619783/10000000000), ⟨(35/16), (283/128)⟩⟩, 0, 8, 6⟩
private theorem valid388 : OrdinaryEvidence p388 Degree8Ordinary.domain := extract 388 p388 rfl

private def p391 : TraceProfile := ⟨⟨11, 7, (45723/32768), (5899/16384), (10347/65536), (3025661321/10000000000), ⟨(141/64), (285/128)⟩⟩, 0, 8, 6⟩
private theorem valid391 : OrdinaryEvidence p391 Degree8Ordinary.domain := extract 391 p391 rfl

private def p394 : TraceProfile := ⟨⟨11, 7, (92413/65536), (23431/65536), (10179/65536), (3094737574/10000000000), ⟨(285/128), (9/4)⟩⟩, 0, 8, 6⟩
private theorem valid394 : OrdinaryEvidence p394 Degree8Ordinary.domain := extract 394 p394 rfl

private def p397 : TraceProfile := ⟨⟨11, 7, (93059/65536), (23323/65536), (10069/65536), (3141241472/10000000000), ⟨(287/128), (145/64)⟩⟩, 0, 8, 6⟩
private theorem valid397 : OrdinaryEvidence p397 Degree8Ordinary.domain := extract 397 p397 rfl

private def p400 : TraceProfile := ⟨⟨11, 7, (47013/32768), (23161/65536), (9907/65536), (3211821918/10000000000), ⟨(145/64), (293/128)⟩⟩, 0, 8, 6⟩
private theorem valid400 : OrdinaryEvidence p400 Degree8Ordinary.domain := extract 400 p400 rfl

private def p403 : TraceProfile := ⟨⟨11, 7, (94671/65536), (23053/65536), (4901/32768), (3258970462/10000000000), ⟨(73/32), (295/128)⟩⟩, 0, 8, 6⟩
private theorem valid403 : OrdinaryEvidence p403 Degree8Ordinary.domain := extract 403 p403 rfl

private def p406 : TraceProfile := ⟨⟨11, 7, (95639/65536), (11447/32768), (4823/32768), (3330665845/10000000000), ⟨(295/128), (149/64)⟩⟩, 0, 8, 6⟩
private theorem valid406 : OrdinaryEvidence p406 Degree8Ordinary.domain := extract 406 p406 rfl

private def p409 : TraceProfile := ⟨⟨11, 7, (24071/16384), (5697/16384), (1193/8192), (3378920745/10000000000), ⟨(297/128), (75/32)⟩⟩, 0, 8, 6⟩
private theorem valid409 : OrdinaryEvidence p409 Degree8Ordinary.domain := extract 409 p409 rfl

private def p412 : TraceProfile := ⟨⟨11, 7, (90639/65536), (11867/32768), (3099/16384), (2663246888/10000000000), ⟨(35/16), (141/64)⟩⟩, 0, 8, 6⟩
private theorem valid412 : OrdinaryEvidence p412 Degree8Ordinary.domain := extract 412 p412 rfl

private def p414 : TraceProfile := ⟨⟨11, 7, (45481/32768), (23679/65536), (1541/8192), (2694152564/10000000000), ⟨(281/128), (283/128)⟩⟩, 0, 8, 6⟩
private theorem valid414 : OrdinaryEvidence p414 Degree8Ordinary.domain := extract 414 p414 rfl

private def p416 : TraceProfile := ⟨⟨11, 7, (22821/16384), (23623/65536), (12261/65536), (2725088298/10000000000), ⟨(141/64), (71/32)⟩⟩, 0, 8, 6⟩
private theorem valid416 : OrdinaryEvidence p416 Degree8Ordinary.domain := extract 416 p416 rfl

private def p418 : TraceProfile := ⟨⟨11, 7, (91607/65536), (1473/4096), (6097/32768), (2755836767/10000000000), ⟨(283/128), (285/128)⟩⟩, 0, 8, 6⟩
private theorem valid418 : OrdinaryEvidence p418 Degree8Ordinary.domain := extract 418 p418 rfl

private def p421 : TraceProfile := ⟨⟨11, 7, (23063/16384), (23459/65536), (6031/32768), (2817890864/10000000000), ⟨(285/128), (287/128)⟩⟩, 0, 8, 6⟩
private theorem valid421 : OrdinaryEvidence p421 Degree8Ordinary.domain := extract 421 p421 rfl

private def p431 : TraceProfile := ⟨⟨11, 7, (24313/16384), (22631/65536), (9393/65536), (3451970509/10000000000), ⟨(75/32), (303/128)⟩⟩, 0, 8, 6⟩
private theorem valid431 : OrdinaryEvidence p431 Degree8Ordinary.domain := extract 431 p431 rfl

private def p434 : TraceProfile := ⟨⟨11, 7, (97897/65536), (22527/65536), (9295/65536), (3500696134/10000000000), ⟨(151/64), (305/128)⟩⟩, 0, 8, 6⟩
private theorem valid434 : OrdinaryEvidence p434 Degree8Ordinary.domain := extract 434 p434 rfl

private def p437 : TraceProfile := ⟨⟨11, 7, (98865/65536), (5593/16384), (4575/32768), (3587166238/10000000000), ⟨(305/128), (77/32)⟩⟩, 0, 8, 6⟩
private theorem valid437 : OrdinaryEvidence p437 Degree8Ordinary.domain := extract 437 p437 rfl

private def p440 : TraceProfile := ⟨⟨11, 7, (49755/32768), (11135/32768), (9055/65536), (3647765148/10000000000), ⟨(307/128), (155/64)⟩⟩, 0, 8, 6⟩
private theorem valid440 : OrdinaryEvidence p440 Degree8Ordinary.domain := extract 440 p440 rfl

private def p443 : TraceProfile := ⟨⟨11, 7, (8763/16384), (16235/65536), (4883/16384), (802892888/10000000000), ⟨(5/4), (83/64)⟩⟩, 0, 8, 6⟩
private theorem valid443 : OrdinaryEvidence p443 Degree8Ordinary.domain := extract 443 p443 rfl

private def p444 : TraceProfile := ⟨⟨11, 7, (4489/8192), (8069/32768), (9515/32768), (988956046/10000000000), ⟨(41/32), (85/64)⟩⟩, 0, 8, 6⟩
private theorem valid444 : OrdinaryEvidence p444 Degree8Ordinary.domain := extract 444 p444 rfl

private def p445 : TraceProfile := ⟨⟨11, 7, (18601/32768), (15981/65536), (9151/32768), (1264596088/10000000000), ⟨(85/64), (11/8)⟩⟩, 0, 8, 6⟩
private theorem valid445 : OrdinaryEvidence p445 Degree8Ordinary.domain := extract 445 p445 rfl

private def p446 : TraceProfile := ⟨⟨11, 7, (19031/32768), (15871/65536), (8917/32768), (1445404249/10000000000), ⟨(87/64), (45/32)⟩⟩, 0, 8, 6⟩
private theorem valid446 : OrdinaryEvidence p446 Degree8Ordinary.domain := extract 446 p446 rfl

private def p447 : TraceProfile := ⟨⟨11, 7, (36987/65536), (2001/8192), (18421/65536), (1171334972/10000000000), ⟨(85/64), (87/64)⟩⟩, 0, 8, 6⟩
private theorem valid447 : OrdinaryEvidence p447 Degree8Ordinary.domain := extract 447 p447 rfl

private def p450 : TraceProfile := ⟨⟨11, 7, (37417/65536), (7977/32768), (2273/8192), (1262603806/10000000000), ⟨(43/32), (11/8)⟩⟩, 0, 8, 6⟩
private theorem valid450 : OrdinaryEvidence p450 Degree8Ordinary.domain := extract 450 p450 rfl

private def p453 : TraceProfile := ⟨⟨11, 7, (37847/65536), (15899/65536), (8975/32768), (1353317151/10000000000), ⟨(87/64), (89/64)⟩⟩, 0, 8, 6⟩
private theorem valid453 : OrdinaryEvidence p453 Degree8Ordinary.domain := extract 453 p453 rfl

private def p456 : TraceProfile := ⟨⟨11, 7, (38277/65536), (15843/65536), (17719/65536), (1443706292/10000000000), ⟨(11/8), (45/32)⟩⟩, 0, 8, 6⟩
private theorem valid456 : OrdinaryEvidence p456 Degree8Ordinary.domain := extract 456 p456 rfl

private def p459 : TraceProfile := ⟨⟨11, 7, (5825/16384), (5165/16384), (7845/32768), (3134466401/10000000000), ⟨(97/64), (25/16)⟩⟩, 0, 8, 6⟩
private theorem valid459 : OrdinaryEvidence p459 Degree8Ordinary.domain := extract 459 p459 rfl

private def p473 : TraceProfile := ⟨⟨11, 7, (23181/65536), (10351/32768), (15789/65536), (3045855978/10000000000), ⟨(97/64), (99/64)⟩⟩, 0, 8, 6⟩
private theorem valid473 : OrdinaryEvidence p473 Degree8Ordinary.domain := extract 473 p473 rfl

private def p474 : TraceProfile := ⟨⟨11, 7, (11709/32768), (20617/65536), (15591/65536), (3134098796/10000000000), ⟨(49/32), (25/16)⟩⟩, 0, 8, 6⟩
private theorem valid474 : OrdinaryEvidence p474 Degree8Ordinary.domain := extract 474 p474 rfl

private def p477 : TraceProfile := ⟨⟨11, 7, (39997/65536), (15609/65536), (16829/65536), (1799549512/10000000000), ⟨(23/16), (47/32)⟩⟩, 0, 8, 6⟩
private theorem valid477 : OrdinaryEvidence p477 Degree8Ordinary.domain := extract 477 p477 rfl

private def p480 : TraceProfile := ⟨⟨11, 7, (10107/16384), (15549/65536), (16615/65536), (1886939933/10000000000), ⟨(93/64), (95/64)⟩⟩, 0, 8, 6⟩
private theorem valid480 : OrdinaryEvidence p480 Degree8Ordinary.domain := extract 480 p480 rfl

private def p483 : TraceProfile := ⟨⟨11, 7, (39137/65536), (15727/65536), (4317/16384), (1622814158/10000000000), ⟨(45/32), (23/16)⟩⟩, 0, 8, 6⟩
private theorem valid483 : OrdinaryEvidence p483 Degree8Ordinary.domain := extract 483 p483 rfl

private def p486 : TraceProfile := ⟨⟨11, 7, (39567/65536), (15669/65536), (17047/65536), (1711392262/10000000000), ⟨(91/64), (93/64)⟩⟩, 0, 8, 6⟩
private theorem valid486 : OrdinaryEvidence p486 Degree8Ordinary.domain := extract 486 p486 rfl

private def p492 : TraceProfile := ⟨⟨11, 7, (41503/65536), (15395/65536), (16093/65536), (2107279672/10000000000), ⟨(3/2), (97/64)⟩⟩, 0, 8, 6⟩
private theorem valid492 : OrdinaryEvidence p492 Degree8Ordinary.domain := extract 492 p492 rfl

private def p495 : TraceProfile := ⟨⟨11, 7, (22945/32768), (18075/65536), (8795/32768), (1641274911/10000000000), ⟨(193/128), (195/128)⟩⟩, 0, 8, 6⟩
private theorem valid495 : OrdinaryEvidence p495 Degree8Ordinary.domain := extract 495 p495 rfl

private def p496 : TraceProfile := ⟨⟨11, 7, (46363/65536), (9001/32768), (2171/8192), (1702686565/10000000000), ⟨(195/128), (197/128)⟩⟩, 0, 8, 6⟩
private theorem valid496 : OrdinaryEvidence p496 Degree8Ordinary.domain := extract 496 p496 rfl

private def p498 : TraceProfile := ⟨⟨11, 7, (46599/65536), (17965/65536), (17259/65536), (1745065331/10000000000), ⟨(49/32), (99/64)⟩⟩, 0, 8, 6⟩
private theorem valid498 : OrdinaryEvidence p498 Degree8Ordinary.domain := extract 498 p498 rfl

private def p500 : TraceProfile := ⟨⟨11, 7, (11709/16384), (2241/8192), (8575/32768), (1787269782/10000000000), ⟨(197/128), (199/128)⟩⟩, 0, 8, 6⟩
private theorem valid500 : OrdinaryEvidence p500 Degree8Ordinary.domain := extract 500 p500 rfl

private def p502 : TraceProfile := ⟨⟨11, 7, (1471/2048), (17891/65536), (8521/32768), (1829376241/10000000000), ⟨(99/64), (25/16)⟩⟩, 0, 8, 6⟩
private theorem valid502 : OrdinaryEvidence p502 Degree8Ordinary.domain := extract 502 p502 rfl

private def p504 : TraceProfile := ⟨⟨11, 7, (41073/65536), (15457/65536), (4075/16384), (1988292359/10000000000), ⟨(95/64), (3/2)⟩⟩, 0, 8, 6⟩
private theorem valid504 : OrdinaryEvidence p504 Degree8Ordinary.domain := extract 504 p504 rfl

private def p507 : TraceProfile := ⟨⟨11, 7, (16515/32768), (4537/16384), (911/4096), (2621161827/10000000000), ⟨(191/128), (193/128)⟩⟩, 0, 8, 6⟩
private theorem valid507 : OrdinaryEvidence p507 Degree8Ordinary.domain := extract 507 p507 rfl

private def p508 : TraceProfile := ⟨⟨11, 7, (21627/32768), (19237/65536), (2371/8192), (992197179/10000000000), ⟨(191/128), (193/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid508 : OrdinaryEvidence p508 Degree8Ordinary.domain := extract 508 p508 rfl

private def p509 : TraceProfile := ⟨⟨11, 7, (44831/65536), (4741/16384), (18167/65536), (1320384623/10000000000), ⟨(99/64), (25/16)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid509 : OrdinaryEvidence p509 Degree8Ordinary.domain := extract 509 p509 rfl

private def p511 : TraceProfile := ⟨⟨11, 7, (44605/65536), (19003/65536), (18279/65536), (1274140647/10000000000), ⟨(197/128), (199/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid511 : OrdinaryEvidence p511 Degree8Ordinary.domain := extract 511 p511 rfl

private def p512 : TraceProfile := ⟨⟨11, 7, (11095/16384), (19043/65536), (2299/8192), (1227523952/10000000000), ⟨(49/32), (99/64)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid512 : OrdinaryEvidence p512 Degree8Ordinary.domain := extract 512 p512 rfl

private def p514 : TraceProfile := ⟨⟨11, 7, (35697/65536), (8081/32768), (9577/32768), (894004567/10000000000), ⟨(41/32), (21/16)⟩⟩, 0, 8, 6⟩
private theorem valid514 : OrdinaryEvidence p514 Degree8Ordinary.domain := extract 514 p514 rfl

private def p517 : TraceProfile := ⟨⟨11, 7, (36127/65536), (1007/4096), (9453/32768), (987040146/10000000000), ⟨(83/64), (85/64)⟩⟩, 0, 8, 6⟩
private theorem valid517 : OrdinaryEvidence p517 Degree8Ordinary.domain := extract 517 p517 rfl

private def p522 : TraceProfile := ⟨⟨11, 7, (11413/32768), (20829/65536), (16093/65536), (2957317843/10000000000), ⟨(95/64), (49/32)⟩⟩, 0, 8, 6⟩
private theorem valid522 : OrdinaryEvidence p522 Degree8Ordinary.domain := extract 522 p522 rfl

private def p523 : TraceProfile := ⟨⟨11, 7, (22945/65536), (20787/65536), (15991/65536), (2956818534/10000000000), ⟨(3/2), (49/32)⟩⟩, 0, 8, 6⟩
private theorem valid523 : OrdinaryEvidence p523 Degree8Ordinary.domain := extract 523 p523 rfl

private def p524 : TraceProfile := ⟨⟨11, 7, (4919/8192), (7849/32768), (17157/65536), (1621384756/10000000000), ⟨(91/64), (23/16)⟩⟩, 0, 8, 6⟩
private theorem valid524 : OrdinaryEvidence p524 Degree8Ordinary.domain := extract 524 p524 rfl

private def p528 : TraceProfile := ⟨⟨11, 7, (19461/32768), (3939/16384), (17379/65536), (1532235919/10000000000), ⟨(45/32), (91/64)⟩⟩, 0, 8, 6⟩
private theorem valid528 : OrdinaryEvidence p528 Degree8Ordinary.domain := extract 528 p528 rfl

private def p533 : TraceProfile := ⟨⟨11, 7, (10053/16384), (15579/65536), (8361/32768), (1798363948/10000000000), ⟨(93/64), (47/32)⟩⟩, 0, 8, 6⟩
private theorem valid533 : OrdinaryEvidence p533 Degree8Ordinary.domain := extract 533 p533 rfl

private def p537 : TraceProfile := ⟨⟨11, 7, (40643/65536), (7759/32768), (16509/65536), (1886096316/10000000000), ⟨(47/32), (95/64)⟩⟩, 0, 8, 6⟩
private theorem valid537 : OrdinaryEvidence p537 Degree8Ordinary.domain := extract 537 p537 rfl

private def p540 : TraceProfile := ⟨⟨11, 7, (42353/65536), (9695/32768), (4861/16384), (800515831/10000000000), ⟨(187/128), (189/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid540 : OrdinaryEvidence p540 Degree8Ordinary.domain := extract 540 p540 rfl

private def p541 : TraceProfile := ⟨⟨11, 7, (20951/32768), (19465/65536), (2461/8192), (703558954/10000000000), ⟨(185/128), (187/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid541 : OrdinaryEvidence p541 Degree8Ordinary.domain := extract 541 p541 rfl

private def p544 : TraceProfile := ⟨⟨11, 7, (21289/32768), (2419/8192), (4831/16384), (848716127/10000000000), ⟨(47/32), (95/64)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid544 : OrdinaryEvidence p544 Degree8Ordinary.domain := extract 544 p544 rfl

private def p546 : TraceProfile := ⟨⟨11, 7, (5463/8192), (2395/8192), (18735/65536), (1086907137/10000000000), ⟨(193/128), (195/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid546 : OrdinaryEvidence p546 Degree8Ordinary.domain := extract 546 p546 rfl

private def p547 : TraceProfile := ⟨⟨11, 7, (43479/65536), (19199/65536), (18851/65536), (1039610529/10000000000), ⟨(3/2), (97/64)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid547 : OrdinaryEvidence p547 Degree8Ordinary.domain := extract 547 p547 rfl

private def p549 : TraceProfile := ⟨⟨11, 7, (10757/16384), (4819/16384), (9543/32768), (944544102/10000000000), ⟨(95/64), (3/2)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid549 : OrdinaryEvidence p549 Degree8Ordinary.domain := extract 549 p549 rfl

private def p551 : TraceProfile := ⟨⟨11, 7, (44155/65536), (9541/32768), (9253/32768), (1180795725/10000000000), ⟨(195/128), (197/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid551 : OrdinaryEvidence p551 Degree8Ordinary.domain := extract 551 p551 rfl

private def p552 : TraceProfile := ⟨⟨11, 7, (5677/16384), (20871/65536), (4049/16384), (2867256310/10000000000), ⟨(95/64), (97/64)⟩⟩, 0, 8, 6⟩
private theorem valid552 : OrdinaryEvidence p552 Degree8Ordinary.domain := extract 552 p552 rfl

private def p553 : TraceProfile := ⟨⟨11, 7, (11413/32768), (20829/65536), (16093/65536), (2866814742/10000000000), ⟨(3/2), (97/64)⟩⟩, 0, 8, 6⟩
private theorem valid553 : OrdinaryEvidence p553 Degree8Ordinary.domain := extract 553 p553 rfl

private def p554 : TraceProfile := ⟨⟨11, 7, (8029/16384), (19003/65536), (14689/65536), (2377674366/10000000000), ⟨(197/128), (199/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid554 : OrdinaryEvidence p554 Degree8Ordinary.domain := extract 554 p554 rfl

private def p557 : TraceProfile := ⟨⟨11, 7, (8709/16384), (8129/32768), (4915/16384), (706329592/10000000000), ⟨(5/4), (41/32)⟩⟩, 0, 8, 6⟩
private theorem valid557 : OrdinaryEvidence p557 Degree8Ordinary.domain := extract 557 p557 rfl

private def p560 : TraceProfile := ⟨⟨11, 7, (35267/65536), (16211/65536), (19405/65536), (800394323/10000000000), ⟨(81/64), (83/64)⟩⟩, 0, 8, 6⟩
private theorem valid560 : OrdinaryEvidence p560 Degree8Ordinary.domain := extract 560 p560 rfl

private def p568 : TraceProfile := ⟨⟨11, 7, (9193/16384), (8017/32768), (18541/65536), (1077457955/10000000000), ⟨(85/64), (43/32)⟩⟩, 0, 8, 6⟩
private theorem valid568 : OrdinaryEvidence p568 Degree8Ordinary.domain := extract 568 p568 rfl

private def p572 : TraceProfile := ⟨⟨11, 7, (18601/32768), (15981/65536), (9151/32768), (1169361844/10000000000), ⟨(43/32), (87/64)⟩⟩, 0, 8, 6⟩
private theorem valid572 : OrdinaryEvidence p572 Degree8Ordinary.domain := extract 572 p572 rfl

private def p577 : TraceProfile := ⟨⟨11, 7, (19031/32768), (15871/65536), (8917/32768), (1351893201/10000000000), ⟨(11/8), (89/64)⟩⟩, 0, 8, 6⟩
private theorem valid577 : OrdinaryEvidence p577 Degree8Ordinary.domain := extract 577 p577 rfl

private def p581 : TraceProfile := ⟨⟨11, 7, (9623/16384), (7907/32768), (17605/65536), (1442338191/10000000000), ⟨(89/64), (45/32)⟩⟩, 0, 8, 6⟩
private theorem valid581 : OrdinaryEvidence p581 Degree8Ordinary.domain := extract 581 p581 rfl

private def p585 : TraceProfile := ⟨⟨11, 7, (12093/16384), (7669/32768), (5239/16384), (40917436/10000000000), ⟨(175/128), (177/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid585 : OrdinaryEvidence p585 Degree8Ordinary.domain := extract 585 p585 rfl

private def p586 : TraceProfile := ⟨⟨11, 7, (8763/16384), (16235/65536), (4883/16384), (703966042/10000000000), ⟨(81/64), (41/32)⟩⟩, 0, 8, 6⟩
private theorem valid586 : OrdinaryEvidence p586 Degree8Ordinary.domain := extract 586 p586 rfl

private def p590 : TraceProfile := ⟨⟨11, 7, (34621/65536), (16281/65536), (19789/65536), (609248843/10000000000), ⟨(5/4), (81/64)⟩⟩, 0, 8, 6⟩
private theorem valid590 : OrdinaryEvidence p590 Degree8Ordinary.domain := extract 590 p590 rfl

private def p596 : TraceProfile := ⟨⟨11, 7, (4489/8192), (8069/32768), (9515/32768), (891746077/10000000000), ⟨(83/64), (21/16)⟩⟩, 0, 8, 6⟩
private theorem valid596 : OrdinaryEvidence p596 Degree8Ordinary.domain := extract 596 p596 rfl

private def p600 : TraceProfile := ⟨⟨11, 7, (18171/32768), (16087/65536), (587/2048), (984832988/10000000000), ⟨(21/16), (85/64)⟩⟩, 0, 8, 6⟩
private theorem valid600 : OrdinaryEvidence p600 Degree8Ordinary.domain := extract 600 p600 rfl

private def p603 : TraceProfile := ⟨⟨11, 7, (9349/16384), (1949/8192), (17931/65536), (566590763/10000000000), ⟨(165/128), (167/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid603 : OrdinaryEvidence p603 Degree8Ordinary.domain := extract 603 p603 rfl

private def p606 : TraceProfile := ⟨⟨11, 7, (47273/65536), (15443/65536), (21489/65536), (-156751837/10000000000), ⟨(171/128), (173/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid606 : OrdinaryEvidence p606 Degree8Ordinary.domain := extract 606 p606 rfl

private def p611 : TraceProfile := ⟨⟨11, 7, (41001/65536), (19613/65536), (2523/8192), (550332986/10000000000), ⟨(181/128), (183/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid611 : OrdinaryEvidence p611 Degree8Ordinary.domain := extract 611 p611 rfl

private def p612 : TraceProfile := ⟨⟨11, 7, (10363/16384), (4885/16384), (9967/32768), (613083235/10000000000), ⟨(183/128), (185/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid612 : OrdinaryEvidence p612 Degree8Ordinary.domain := extract 612 p612 rfl

private def p614 : TraceProfile := ⟨⟨11, 7, (42127/65536), (4857/16384), (9783/32768), (752105393/10000000000), ⟨(93/64), (47/32)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid614 : OrdinaryEvidence p614 Degree8Ordinary.domain := extract 614 p614 rfl

private def p634 : TraceProfile := ⟨⟨11, 7, (37847/65536), (1943/8192), (17707/65536), (665734030/10000000000), ⟨(167/128), (169/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid634 : OrdinaryEvidence p634 Degree8Ordinary.domain := extract 634 p634 rfl

private def p635 : TraceProfile := ⟨⟨11, 7, (10025/16384), (19757/65536), (20695/65536), (424704814/10000000000), ⟨(177/128), (179/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid635 : OrdinaryEvidence p635 Degree8Ordinary.domain := extract 635 p635 rfl

private def p636 : TraceProfile := ⟨⟨11, 7, (23911/32768), (15391/65536), (21221/65536), (-57541900/10000000000), ⟨(173/128), (175/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid636 : OrdinaryEvidence p636 Degree8Ordinary.domain := extract 636 p636 rfl

private def p637 : TraceProfile := ⟨⟨11, 7, (40325/65536), (19721/65536), (10283/32768), (455994775/10000000000), ⟨(89/64), (45/32)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid637 : OrdinaryEvidence p637 Degree8Ordinary.domain := extract 637 p637 rfl

private def p639 : TraceProfile := ⟨⟨11, 7, (39875/65536), (1237/4096), (20825/65536), (393165672/10000000000), ⟨(11/8), (89/64)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid639 : OrdinaryEvidence p639 Degree8Ordinary.domain := extract 639 p639 rfl

private def p640 : TraceProfile := ⟨⟨11, 7, (9687/16384), (15443/65536), (4317/16384), (862158801/10000000000), ⟨(171/128), (173/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid640 : OrdinaryEvidence p640 Degree8Ordinary.domain := extract 640 p640 rfl

private def p641 : TraceProfile := ⟨⟨11, 7, (39199/65536), (15391/65536), (4263/16384), (959367621/10000000000), ⟨(173/128), (175/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid641 : OrdinaryEvidence p641 Degree8Ordinary.domain := extract 641 p641 rfl

private def p642 : TraceProfile := ⟨⟨11, 7, (38523/65536), (15469/65536), (543/2048), (813325806/10000000000), ⟨(85/64), (43/32)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid642 : OrdinaryEvidence p642 Degree8Ordinary.domain := extract 642 p642 rfl

private def p643 : TraceProfile := ⟨⟨11, 7, (38973/65536), (15417/65536), (2145/8192), (910862004/10000000000), ⟨(43/32), (87/64)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid643 : OrdinaryEvidence p643 Degree8Ordinary.domain := extract 643 p643 rfl

private def p644 : TraceProfile := ⟨⟨11, 7, (39649/65536), (19827/65536), (5239/16384), (393430738/10000000000), ⟨(175/128), (177/128)⟩⟩, (5325/32768), 8, 6⟩
private theorem valid644 : OrdinaryEvidence p644 Degree8Ordinary.domain := extract 644 p644 rfl

private def p645 : TraceProfile := ⟨⟨11, 7, (39649/65536), (7669/32768), (2105/8192), (1055901773/10000000000), ⟨(175/128), (177/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid645 : OrdinaryEvidence p645 Degree8Ordinary.domain := extract 645 p645 rfl

private def p646 : TraceProfile := ⟨⟨11, 7, (11887/16384), (15417/65536), (10677/32768), (-107035192/10000000000), ⟨(43/32), (87/64)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid646 : OrdinaryEvidence p646 Degree8Ordinary.domain := extract 646 p646 rfl

private def p647 : TraceProfile := ⟨⟨11, 7, (36495/65536), (15685/65536), (18389/65536), (389007941/10000000000), ⟨(161/128), (163/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid647 : OrdinaryEvidence p647 Degree8Ordinary.domain := extract 647 p647 rfl

private def p648 : TraceProfile := ⟨⟨11, 7, (18473/32768), (15639/65536), (9079/32768), (466648578/10000000000), ⟨(163/128), (165/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid648 : OrdinaryEvidence p648 Degree8Ordinary.domain := extract 648 p648 rfl

private def p651 : TraceProfile := ⟨⟨11, 7, (18811/32768), (973/4096), (17819/65536), (616194570/10000000000), ⟨(83/64), (21/16)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid651 : OrdinaryEvidence p651 Degree8Ordinary.domain := extract 651 p651 rfl

private def p652 : TraceProfile := ⟨⟨11, 7, (4759/8192), (15519/65536), (4399/16384), (715159417/10000000000), ⟨(21/16), (85/64)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid652 : OrdinaryEvidence p652 Degree8Ordinary.domain := extract 652 p652 rfl

private def p653 : TraceProfile := ⟨⟨11, 7, (18135/32768), (15707/65536), (18505/65536), (360568573/10000000000), ⟨(5/4), (81/64)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid653 : OrdinaryEvidence p653 Degree8Ordinary.domain := extract 653 p653 rfl

private def p654 : TraceProfile := ⟨⟨11, 7, (36721/65536), (7831/32768), (18273/65536), (417775102/10000000000), ⟨(81/64), (41/32)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid654 : OrdinaryEvidence p654 Degree8Ordinary.domain := extract 654 p654 rfl

private def p667 : TraceProfile := ⟨⟨11, 7, (5097/8192), (19649/65536), (20311/65536), (518653601/10000000000), ⟨(45/32), (91/64)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid667 : OrdinaryEvidence p667 Degree8Ordinary.domain := extract 667 p667 rfl

private def p668 : TraceProfile := ⟨⟨11, 7, (20613/32768), (2447/8192), (20059/65536), (581346509/10000000000), ⟨(91/64), (23/16)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid668 : OrdinaryEvidence p668 Degree8Ordinary.domain := extract 668 p668 rfl

private def p670 : TraceProfile := ⟨⟨11, 7, (5411/16384), (21239/65536), (17157/65536), (2503020944/10000000000), ⟨(45/32), (93/64)⟩⟩, 0, 8, 6⟩
private theorem valid670 : OrdinaryEvidence p670 Degree8Ordinary.domain := extract 670 p670 rfl

private def p671 : TraceProfile := ⟨⟨11, 7, (22117/65536), (21077/65536), (8361/32768), (2686679806/10000000000), ⟨(23/16), (95/64)⟩⟩, 0, 8, 6⟩
private theorem valid671 : OrdinaryEvidence p671 Degree8Ordinary.domain := extract 671 p671 rfl

private def p677 : TraceProfile := ⟨⟨11, 7, (2979/4096), (17797/65536), (13725/65536), (2232414051/10000000000), ⟨(25/16), (203/128)⟩⟩, 0, 8, 6⟩
private theorem valid677 : OrdinaryEvidence p677 Degree8Ordinary.domain := extract 677 p677 rfl

private def p680 : TraceProfile := ⟨⟨11, 7, (48137/65536), (8861/32768), (6777/32768), (2313439923/10000000000), ⟨(101/64), (205/128)⟩⟩, 0, 8, 6⟩
private theorem valid680 : OrdinaryEvidence p680 Degree8Ordinary.domain := extract 680 p680 rfl

private def p683 : TraceProfile := ⟨⟨11, 7, (24423/32768), (22891/65536), (16257/65536), (1778472133/10000000000), ⟨(205/128), (13/8)⟩⟩, 0, 8, 6⟩
private theorem valid683 : OrdinaryEvidence p683 Degree8Ordinary.domain := extract 683 p683 rfl

private def p686 : TraceProfile := ⟨⟨11, 7, (33627/32768), (4383/16384), (16055/65536), (1132612100/10000000000), ⟨(207/128), (105/64)⟩⟩, 0, 8, 6⟩
private theorem valid686 : OrdinaryEvidence p686 Degree8Ordinary.domain := extract 686 p686 rfl

private def p693 : TraceProfile := ⟨⟨11, 7, (68221/65536), (22643/65536), (291/1024), (606958635/10000000000), ⟨(105/64), (213/128)⟩⟩, 0, 8, 6⟩
private theorem valid693 : OrdinaryEvidence p693 Degree8Ordinary.domain := extract 693 p693 rfl

private def p696 : TraceProfile := ⟨⟨11, 7, (68867/65536), (1409/4096), (9197/32768), (686384353/10000000000), ⟨(53/32), (215/128)⟩⟩, 0, 8, 6⟩
private theorem valid696 : OrdinaryEvidence p696 Degree8Ordinary.domain := extract 696 p696 rfl

private def p699 : TraceProfile := ⟨⟨11, 7, (34917/32768), (11197/32768), (2257/8192), (804730911/10000000000), ⟨(215/128), (109/64)⟩⟩, 0, 8, 6⟩
private theorem valid699 : OrdinaryEvidence p699 Degree8Ordinary.domain := extract 699 p699 rfl

private def p702 : TraceProfile := ⟨⟨11, 7, (70479/65536), (22295/65536), (3773/16384), (1190804665/10000000000), ⟨(217/128), (55/32)⟩⟩, 0, 8, 6⟩
private theorem valid702 : OrdinaryEvidence p702 Degree8Ordinary.domain := extract 702 p702 rfl

private def p715 : TraceProfile := ⟨⟨11, 7, (24009/32768), (17741/65536), (3399/16384), (2224006325/10000000000), ⟨(101/64), (51/32)⟩⟩, 0, 8, 6⟩
private theorem valid715 : OrdinaryEvidence p715 Degree8Ordinary.domain := extract 715 p715 rfl

private def p717 : TraceProfile := ⟨⟨11, 7, (48255/65536), (11507/32768), (8257/32768), (1691045283/10000000000), ⟨(203/128), (205/128)⟩⟩, 0, 8, 6⟩
private theorem valid717 : OrdinaryEvidence p717 Degree8Ordinary.domain := extract 717 p717 rfl

private def p719 : TraceProfile := ⟨⟨11, 7, (47545/65536), (2227/8192), (1721/8192), (2142464552/10000000000), ⟨(25/16), (101/64)⟩⟩, 0, 8, 6⟩
private theorem valid719 : OrdinaryEvidence p719 Degree8Ordinary.domain := extract 719 p719 rfl

private def p721 : TraceProfile := ⟨⟨11, 7, (23891/32768), (8889/32768), (6841/32768), (2183302697/10000000000), ⟨(201/128), (203/128)⟩⟩, 0, 8, 6⟩
private theorem valid721 : OrdinaryEvidence p721 Degree8Ordinary.domain := extract 721 p721 rfl

private def p734 : TraceProfile := ⟨⟨11, 7, (49319/65536), (2849/8192), (16055/65536), (1860504157/10000000000), ⟨(207/128), (105/64)⟩⟩, 0, 8, 6⟩
private theorem valid734 : OrdinaryEvidence p734 Degree8Ordinary.domain := extract 734 p734 rfl

private def p735 : TraceProfile := ⟨⟨11, 7, (49201/65536), (22817/65536), (16105/65536), (1741892660/10000000000), ⟨(207/128), (209/128)⟩⟩, 0, 8, 6⟩
private theorem valid735 : OrdinaryEvidence p735 Degree8Ordinary.domain := extract 735 p735 rfl

private def p737 : TraceProfile := ⟨⟨11, 7, (24719/32768), (22767/65536), (16005/65536), (1782937714/10000000000), ⟨(13/8), (105/64)⟩⟩, 0, 8, 6⟩
private theorem valid737 : OrdinaryEvidence p737 Degree8Ordinary.domain := extract 737 p737 rfl

private def p739 : TraceProfile := ⟨⟨11, 7, (45507/65536), (18845/65536), (4459/16384), (1458282900/10000000000), ⟨(201/128), (203/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid739 : OrdinaryEvidence p739 Degree8Ordinary.domain := extract 739 p739 rfl

private def p740 : TraceProfile := ⟨⟨11, 7, (45957/65536), (18765/65536), (17619/65536), (1549396879/10000000000), ⟨(203/128), (205/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid740 : OrdinaryEvidence p740 Degree8Ordinary.domain := extract 740 p740 rfl

private def p741 : TraceProfile := ⟨⟨11, 7, (11433/16384), (18805/65536), (17727/65536), (1503940442/10000000000), ⟨(101/64), (51/32)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid741 : OrdinaryEvidence p741 Degree8Ordinary.domain := extract 741 p741 rfl

private def p742 : TraceProfile := ⟨⟨11, 7, (6091/8192), (22915/65536), (4077/16384), (1659419720/10000000000), ⟨(205/128), (207/128)⟩⟩, 0, 8, 6⟩
private theorem valid742 : OrdinaryEvidence p742 Degree8Ordinary.domain := extract 742 p742 rfl

private def p744 : TraceProfile := ⟨⟨11, 7, (48965/65536), (11433/32768), (8103/32768), (1700698096/10000000000), ⟨(103/64), (13/8)⟩⟩, 0, 8, 6⟩
private theorem valid744 : OrdinaryEvidence p744 Degree8Ordinary.domain := extract 744 p744 rfl

private def p746 : TraceProfile := ⟨⟨11, 7, (67415/65536), (17513/65536), (16005/65536), (1070542495/10000000000), ⟨(13/8), (105/64)⟩⟩, 0, 8, 6⟩
private theorem valid746 : OrdinaryEvidence p746 Degree8Ordinary.domain := extract 746 p746 rfl

private def p748 : TraceProfile := ⟨⟨11, 7, (45281/65536), (18885/65536), (8973/32768), (1412491831/10000000000), ⟨(25/16), (101/64)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid748 : OrdinaryEvidence p748 Degree8Ordinary.domain := extract 748 p748 rfl

private def p750 : TraceProfile := ⟨⟨11, 7, (17015/16384), (5667/16384), (18681/65536), (503379766/10000000000), ⟨(105/64), (53/32)⟩⟩, 0, 8, 6⟩
private theorem valid750 : OrdinaryEvidence p750 Degree8Ordinary.domain := extract 750 p750 rfl

private def p752 : TraceProfile := ⟨⟨11, 7, (68383/65536), (11309/32768), (9283/32768), (515717526/10000000000), ⟨(211/128), (213/128)⟩⟩, 0, 8, 6⟩
private theorem valid752 : OrdinaryEvidence p752 Degree8Ordinary.domain := extract 752 p752 rfl

private def p754 : TraceProfile := ⟨⟨11, 7, (68705/65536), (22569/65536), (18451/65536), (555698504/10000000000), ⟨(53/32), (107/64)⟩⟩, 0, 8, 6⟩
private theorem valid754 : OrdinaryEvidence p754 Degree8Ordinary.domain := extract 754 p754 rfl

private def p756 : TraceProfile := ⟨⟨11, 7, (17257/16384), (22519/65536), (18337/65536), (595559300/10000000000), ⟨(213/128), (215/128)⟩⟩, 0, 8, 6⟩
private theorem valid756 : OrdinaryEvidence p756 Degree8Ordinary.domain := extract 756 p756 rfl

private def p757 : TraceProfile := ⟨⟨11, 7, (69673/65536), (22419/65536), (283/1024), (674977722/10000000000), ⟨(215/128), (217/128)⟩⟩, 0, 8, 6⟩
private theorem valid757 : OrdinaryEvidence p757 Degree8Ordinary.domain := extract 757 p757 rfl

private def p759 : TraceProfile := ⟨⟨11, 7, (17499/16384), (22369/65536), (18001/65536), (714440616/10000000000), ⟨(27/16), (109/64)⟩⟩, 0, 8, 6⟩
private theorem valid759 : OrdinaryEvidence p759 Degree8Ordinary.domain := extract 759 p759 rfl

private def p761 : TraceProfile := ⟨⟨11, 7, (35159/32768), (1395/4096), (8945/32768), (753793419/10000000000), ⟨(217/128), (219/128)⟩⟩, 0, 8, 6⟩
private theorem valid761 : OrdinaryEvidence p761 Degree8Ordinary.domain := extract 761 p761 rfl

private def p763 : TraceProfile := ⟨⟨11, 7, (70641/65536), (11135/32768), (17781/65536), (792975963/10000000000), ⟨(109/64), (55/32)⟩⟩, 0, 8, 6⟩
private theorem valid763 : OrdinaryEvidence p763 Degree8Ordinary.domain := extract 763 p763 rfl

private def p767 : TraceProfile := ⟨⟨11, 7, (27557/65536), (19083/65536), (3141/16384), (4659272332/10000000000), ⟨(115/64), (59/32)⟩⟩, 0, 8, 6⟩
private theorem valid767 : OrdinaryEvidence p767 Degree8Ordinary.domain := extract 767 p767 rfl

private def p770 : TraceProfile := ⟨⟨11, 7, (35643/32768), (11085/32768), (7431/32768), (1181360252/10000000000), ⟨(55/32), (111/64)⟩⟩, 0, 8, 6⟩
private theorem valid770 : OrdinaryEvidence p770 Degree8Ordinary.domain := extract 770 p770 rfl

private def p772 : TraceProfile := ⟨⟨11, 7, (8951/8192), (2765/8192), (3693/16384), (1199382802/10000000000), ⟨(221/128), (223/128)⟩⟩, 0, 8, 6⟩
private theorem valid772 : OrdinaryEvidence p772 Degree8Ordinary.domain := extract 772 p772 rfl

private def p781 : TraceProfile := ⟨⟨11, 7, (5801/8192), (18685/65536), (8703/32768), (1639643864/10000000000), ⟨(205/128), (207/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid781 : OrdinaryEvidence p781 Degree8Ordinary.domain := extract 781 p781 rfl

private def p783 : TraceProfile := ⟨⟨11, 7, (23429/32768), (4651/16384), (17195/65536), (1729405417/10000000000), ⟨(207/128), (209/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid783 : OrdinaryEvidence p783 Degree8Ordinary.domain := extract 783 p783 rfl

private def p786 : TraceProfile := ⟨⟨11, 7, (11771/16384), (4641/16384), (17091/65536), (1773897574/10000000000), ⟨(13/8), (105/64)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid786 : OrdinaryEvidence p786 Degree8Ordinary.domain := extract 786 p786 rfl

private def p787 : TraceProfile := ⟨⟨11, 7, (46633/65536), (18645/65536), (4325/16384), (1684567396/10000000000), ⟨(103/64), (13/8)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid787 : OrdinaryEvidence p787 Degree8Ordinary.domain := extract 787 p787 rfl

private def p815 : TraceProfile := ⟨⟨11, 7, (85801/65536), (12291/32768), (3369/16384), (2165891551/10000000000), ⟨(265/128), (267/128)⟩⟩, 0, 8, 6⟩
private theorem valid815 : OrdinaryEvidence p815 Degree8Ordinary.domain := extract 815 p815 rfl

private def p817 : TraceProfile := ⟨⟨11, 7, (21531/16384), (24525/65536), (13401/65536), (2199947340/10000000000), ⟨(133/64), (67/32)⟩⟩, 0, 8, 6⟩
private theorem valid817 : OrdinaryEvidence p817 Degree8Ordinary.domain := extract 817 p817 rfl

private def p819 : TraceProfile := ⟨⟨11, 7, (43223/32768), (24467/65536), (13325/65536), (2232296289/10000000000), ⟨(267/128), (269/128)⟩⟩, 0, 8, 6⟩
private theorem valid819 : OrdinaryEvidence p819 Degree8Ordinary.domain := extract 819 p819 rfl

private def p821 : TraceProfile := ⟨⟨11, 7, (86769/65536), (12205/32768), (13251/65536), (2264448230/10000000000), ⟨(67/32), (135/64)⟩⟩, 0, 8, 6⟩
private theorem valid821 : OrdinaryEvidence p821 Degree8Ordinary.domain := extract 821 p821 rfl

private def p828 : TraceProfile := ⟨⟨11, 7, (79995/65536), (25641/65536), (14945/65536), (1529098541/10000000000), ⟨(247/128), (249/128)⟩⟩, 0, 8, 6⟩
private theorem valid828 : OrdinaryEvidence p828 Degree8Ordinary.domain := extract 828 p828 rfl

private def p830 : TraceProfile := ⟨⟨11, 7, (80317/65536), (12791/32768), (7429/32768), (1565992629/10000000000), ⟨(31/16), (125/64)⟩⟩, 0, 8, 6⟩
private theorem valid830 : OrdinaryEvidence p830 Degree8Ordinary.domain := extract 830 p830 rfl

private def p832 : TraceProfile := ⟨⟨11, 7, (39675/32768), (25761/65536), (15121/65536), (1455194836/10000000000), ⟨(245/128), (247/128)⟩⟩, 0, 8, 6⟩
private theorem valid832 : OrdinaryEvidence p832 Degree8Ordinary.domain := extract 832 p832 rfl

private def p834 : TraceProfile := ⟨⟨11, 7, (9959/8192), (25701/65536), (15033/65536), (1492201784/10000000000), ⟨(123/64), (31/16)⟩⟩, 0, 8, 6⟩
private theorem valid834 : OrdinaryEvidence p834 Degree8Ordinary.domain := extract 834 p834 rfl

private def p837 : TraceProfile := ⟨⟨11, 7, (82575/65536), (12583/32768), (14267/65536), (1816731211/10000000000), ⟨(255/128), (257/128)⟩⟩, 0, 8, 6⟩
private theorem valid837 : OrdinaryEvidence p837 Degree8Ordinary.domain := extract 837 p837 rfl

private def p839 : TraceProfile := ⟨⟨11, 7, (41449/32768), (25107/65536), (7093/32768), (1850140330/10000000000), ⟨2, (129/64)⟩⟩, 0, 8, 6⟩
private theorem valid839 : OrdinaryEvidence p839 Degree8Ordinary.domain := extract 839 p839 rfl

private def p841 : TraceProfile := ⟨⟨11, 7, (20805/16384), (3131/8192), (1763/8192), (1883521877/10000000000), ⟨(257/128), (259/128)⟩⟩, 0, 8, 6⟩
private theorem valid841 : OrdinaryEvidence p841 Degree8Ordinary.domain := extract 841 p841 rfl

private def p843 : TraceProfile := ⟨⟨11, 7, (83543/65536), (24989/65536), (1753/8192), (1917870332/10000000000), ⟨(129/64), (65/32)⟩⟩, 0, 8, 6⟩
private theorem valid843 : OrdinaryEvidence p843 Degree8Ordinary.domain := extract 843 p843 rfl

private def p846 : TraceProfile := ⟨⟨11, 7, (80963/65536), (12731/32768), (7343/32768), (1639815449/10000000000), ⟨(125/64), (63/32)⟩⟩, 0, 8, 6⟩
private theorem valid846 : OrdinaryEvidence p846 Degree8Ordinary.domain := extract 846 p846 rfl

private def p848 : TraceProfile := ⟨⟨11, 7, (81285/65536), (25403/65536), (14601/65536), (1676956169/10000000000), ⟨(251/128), (253/128)⟩⟩, 0, 8, 6⟩
private theorem valid848 : OrdinaryEvidence p848 Degree8Ordinary.domain := extract 848 p848 rfl

private def p850 : TraceProfile := ⟨⟨11, 7, (10201/8192), (25343/65536), (14517/65536), (1714726404/10000000000), ⟨(63/32), (127/64)⟩⟩, 0, 8, 6⟩
private theorem valid850 : OrdinaryEvidence p850 Degree8Ordinary.domain := extract 850 p850 rfl

private def p852 : TraceProfile := ⟨⟨11, 7, (40965/32768), (6321/16384), (14433/65536), (1749565841/10000000000), ⟨(253/128), (255/128)⟩⟩, 0, 8, 6⟩
private theorem valid852 : OrdinaryEvidence p852 Degree8Ordinary.domain := extract 852 p852 rfl

private def p871 : TraceProfile := ⟨⟨11, 7, (77737/65536), (2647/8192), (13177/65536), (1750958715/10000000000), ⟨(15/8), (121/64)⟩⟩, 0, 8, 6⟩
private theorem valid871 : OrdinaryEvidence p871 Degree8Ordinary.domain := extract 871 p871 rfl

private def p873 : TraceProfile := ⟨⟨11, 7, (19515/16384), (21127/65536), (13099/65536), (1787019755/10000000000), ⟨(241/128), (243/128)⟩⟩, 0, 8, 6⟩
private theorem valid873 : OrdinaryEvidence p873 Degree8Ordinary.domain := extract 873 p873 rfl

private def p875 : TraceProfile := ⟨⟨11, 7, (39191/32768), (10539/32768), (6511/32768), (1823007050/10000000000), ⟨(121/64), (61/32)⟩⟩, 0, 8, 6⟩
private theorem valid875 : OrdinaryEvidence p875 Degree8Ordinary.domain := extract 875 p875 rfl

private def p877 : TraceProfile := ⟨⟨11, 7, (78705/65536), (12941/32768), (3825/16384), (1384296492/10000000000), ⟨(243/128), (245/128)⟩⟩, 0, 8, 6⟩
private theorem valid877 : OrdinaryEvidence p877 Degree8Ordinary.domain := extract 877 p877 rfl

private def p879 : TraceProfile := ⟨⟨11, 7, (21047/16384), (3109/8192), (1733/8192), (1988584844/10000000000), ⟨(65/32), (131/64)⟩⟩, 0, 8, 6⟩
private theorem valid879 : OrdinaryEvidence p879 Degree8Ordinary.domain := extract 879 p879 rfl

private def p881 : TraceProfile := ⟨⟨11, 7, (84511/65536), (12407/32768), (6893/32768), (2023841432/10000000000), ⟨(261/128), (263/128)⟩⟩, 0, 8, 6⟩
private theorem valid881 : OrdinaryEvidence p881 Degree8Ordinary.domain := extract 881 p881 rfl

private def p883 : TraceProfile := ⟨⟨11, 7, (84833/65536), (6189/16384), (13707/65536), (2059166915/10000000000), ⟨(131/64), (33/16)⟩⟩, 0, 8, 6⟩
private theorem valid883 : OrdinaryEvidence p883 Degree8Ordinary.domain := extract 883 p883 rfl

private def p885 : TraceProfile := ⟨⟨11, 7, (21289/16384), (12349/32768), (6815/32768), (2094475287/10000000000), ⟨(263/128), (265/128)⟩⟩, 0, 8, 6⟩
private theorem valid885 : OrdinaryEvidence p885 Degree8Ordinary.domain := extract 885 p885 rfl

private def p887 : TraceProfile := ⟨⟨11, 7, (36279/32768), (2547/8192), (6203/32768), (2857486475/10000000000), ⟨(263/128), (265/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid887 : OrdinaryEvidence p887 Degree8Ordinary.domain := extract 887 p887 rfl

private def p888 : TraceProfile := ⟨⟨11, 7, (18277/16384), (20281/65536), (12269/65536), (2929838962/10000000000), ⟨(265/128), (267/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid888 : OrdinaryEvidence p888 Degree8Ordinary.domain := extract 888 p888 rfl

private def p890 : TraceProfile := ⟨⟨11, 7, (73383/65536), (20233/65536), (12201/65536), (2965903771/10000000000), ⟨(133/64), (67/32)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid890 : OrdinaryEvidence p890 Degree8Ordinary.domain := extract 890 p890 rfl

private def p894 : TraceProfile := ⟨⟨11, 7, (36829/32768), (10093/32768), (6067/32768), (3001734326/10000000000), ⟨(267/128), (269/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid894 : OrdinaryEvidence p894 Degree8Ordinary.domain := extract 894 p894 rfl

private def p896 : TraceProfile := ⟨⟨11, 7, (18483/16384), (10069/32768), (12067/65536), (3037632265/10000000000), ⟨(67/32), (135/64)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid896 : OrdinaryEvidence p896 Degree8Ordinary.domain := extract 896 p896 rfl

private def p899 : TraceProfile := ⟨⟨11, 7, (75307/65536), (311/1024), (2935/16384), (3214709283/10000000000), ⟨(273/128), (275/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid899 : OrdinaryEvidence p899 Degree8Ordinary.domain := extract 899 p899 rfl

private def p900 : TraceProfile := ⟨⟨11, 7, (4741/4096), (19811/65536), (11613/65536), (3284748741/10000000000), ⟨(275/128), (277/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid900 : OrdinaryEvidence p900 Degree8Ordinary.domain := extract 900 p900 rfl

private def p902 : TraceProfile := ⟨⟨11, 7, (38203/32768), (9859/32768), (359/2048), (3354323539/10000000000), ⟨(277/128), (279/128)⟩⟩, (15565/65536), 8, 6⟩
private theorem valid902 : OrdinaryEvidence p902 Degree8Ordinary.domain := extract 902 p902 rfl

private def p909 : TraceProfile := ⟨⟨11, 7, (44305/65536), (3703/16384), (8097/65536), (7993422753/10000000000), ⟨(85/32), (173/64)⟩⟩, 0, 8, 6⟩
private theorem valid909 : OrdinaryEvidence p909 Degree8Ordinary.domain := extract 909 p909 rfl

private def p910 : TraceProfile := ⟨⟨11, 7, (44305/65536), (14683/65536), (7941/65536), (8129080576/10000000000), ⟨(43/16), (175/64)⟩⟩, 0, 8, 6⟩
private theorem valid910 : OrdinaryEvidence p910 Degree8Ordinary.domain := extract 910 p910 rfl

private def p911 : TraceProfile := ⟨⟨11, 7, (44305/65536), (3623/16384), (1929/16384), (8329425111/10000000000), ⟨(175/64), (89/32)⟩⟩, 0, 8, 6⟩
private theorem valid911 : OrdinaryEvidence p911 Degree8Ordinary.domain := extract 911 p911 rfl

private def p912 : TraceProfile := ⟨⟨11, 7, (44305/65536), (7183/32768), (7571/65536), (8461025771/10000000000), ⟨(177/64), (45/16)⟩⟩, 0, 8, 6⟩
private theorem valid912 : OrdinaryEvidence p912 Degree8Ordinary.domain := extract 912 p912 rfl

private def p913 : TraceProfile := ⟨⟨11, 7, (44305/65536), (7091/32768), (115/1024), (8655463989/10000000000), ⟨(45/16), (183/64)⟩⟩, 0, 8, 6⟩
private theorem valid913 : OrdinaryEvidence p913 Degree8Ordinary.domain := extract 913 p913 rfl

private def p914 : TraceProfile := ⟨⟨11, 7, (44305/65536), (14061/65536), (903/8192), (8783216029/10000000000), ⟨(91/32), (185/64)⟩⟩, 0, 8, 6⟩
private theorem valid914 : OrdinaryEvidence p914 Degree8Ordinary.domain := extract 914 p914 rfl

private def p915 : TraceProfile := ⟨⟨11, 7, (44305/65536), (13883/65536), (7027/65536), (8971970095/10000000000), ⟨(185/64), (47/16)⟩⟩, 0, 8, 6⟩
private theorem valid915 : OrdinaryEvidence p915 Degree8Ordinary.domain := extract 915 p915 rfl

private def p916 : TraceProfile := ⟨⟨11, 7, (44305/65536), (6883/32768), (6899/65536), (9096072738/10000000000), ⟨(187/64), (95/32)⟩⟩, 0, 8, 6⟩
private theorem valid916 : OrdinaryEvidence p916 Degree8Ordinary.domain := extract 916 p916 rfl

private def p920 : TraceProfile := ⟨⟨11, 7, (106929/65536), (21141/65536), (8055/65536), (4304282511/10000000000), ⟨(165/64), (333/128)⟩⟩, 0, 8, 6⟩
private theorem valid920 : OrdinaryEvidence p920 Degree8Ordinary.domain := extract 920 p920 rfl

private def p923 : TraceProfile := ⟨⟨11, 7, (53787/32768), (21047/65536), (997/8192), (4360712149/10000000000), ⟨(83/32), (335/128)⟩⟩, 0, 8, 6⟩
private theorem valid923 : OrdinaryEvidence p923 Degree8Ordinary.domain := extract 923 p923 rfl

private def p926 : TraceProfile := ⟨⟨11, 7, (108541/65536), (20907/65536), (3929/32768), (4445636935/10000000000), ⟨(335/128), (169/64)⟩⟩, 0, 8, 6⟩
private theorem valid926 : OrdinaryEvidence p926 Degree8Ordinary.domain := extract 926 p926 rfl

private def p929 : TraceProfile := ⟨⟨11, 7, (109187/65536), (10407/32768), (7781/65536), (4501200216/10000000000), ⟨(337/128), (85/32)⟩⟩, 0, 8, 6⟩
private theorem valid929 : OrdinaryEvidence p929 Degree8Ordinary.domain := extract 929 p929 rfl

private def p931 : TraceProfile := ⟨⟨11, 7, (103703/65536), (21621/65536), (4235/32768), (4025110655/10000000000), ⟨(5/2), (323/128)⟩⟩, 0, 8, 6⟩
private theorem valid931 : OrdinaryEvidence p931 Degree8Ordinary.domain := extract 931 p931 rfl

private def p934 : TraceProfile := ⟨⟨11, 7, (26087/16384), (5381/16384), (8385/65536), (4083786138/10000000000), ⟨(161/64), (325/128)⟩⟩, 0, 8, 6⟩
private theorem valid934 : OrdinaryEvidence p934 Degree8Ordinary.domain := extract 934 p934 rfl

private def p937 : TraceProfile := ⟨⟨11, 7, (26329/16384), (21379/65536), (8259/65536), (4168601894/10000000000), ⟨(325/128), (41/16)⟩⟩, 0, 8, 6⟩
private theorem valid937 : OrdinaryEvidence p937 Degree8Ordinary.domain := extract 937 p937 rfl

private def p940 : TraceProfile := ⟨⟨11, 7, (105961/65536), (21283/65536), (8177/65536), (4222294277/10000000000), ⟨(327/128), (165/64)⟩⟩, 0, 8, 6⟩
private theorem valid940 : OrdinaryEvidence p940 Degree8Ordinary.domain := extract 940 p940 rfl

private def p944 : TraceProfile := ⟨⟨11, 7, (55077/32768), (20677/65536), (1917/16384), (4579153716/10000000000), ⟨(85/32), (343/128)⟩⟩, 0, 8, 6⟩
private theorem valid944 : OrdinaryEvidence p944 Degree8Ordinary.domain := extract 944 p944 rfl

def ordinary : OrdinaryTable 8 :=
  ⟨Degree8Ordinary.domain, by decide +kernel, by decide +kernel, fun id =>
    (if id<473 then (if id<173 then (if id<85 then (if id<31 then (if id<19 then (if id<12 then (if id<2 then (if id<1 then (if id=0 then some ⟨p0,valid0⟩ else none) else (if id=1 then some ⟨p1,valid1⟩ else none)) else (if id<6 then (if id=2 then some ⟨p2,valid2⟩ else none) else (if id<11 then (if id=6 then some ⟨p6,valid6⟩ else none) else (if id=11 then some ⟨p11,valid11⟩ else none)))) else (if id<16 then (if id<13 then (if id=12 then some ⟨p12,valid12⟩ else none) else (if id=13 then some ⟨p13,valid13⟩ else none)) else (if id<17 then (if id=16 then some ⟨p16,valid16⟩ else none) else (if id<18 then (if id=17 then some ⟨p17,valid17⟩ else none) else (if id=18 then some ⟨p18,valid18⟩ else none))))) else (if id<24 then (if id<21 then (if id<20 then (if id=19 then some ⟨p19,valid19⟩ else none) else (if id=20 then some ⟨p20,valid20⟩ else none)) else (if id<22 then (if id=21 then some ⟨p21,valid21⟩ else none) else (if id<23 then (if id=22 then some ⟨p22,valid22⟩ else none) else (if id=23 then some ⟨p23,valid23⟩ else none)))) else (if id<26 then (if id<25 then (if id=24 then some ⟨p24,valid24⟩ else none) else (if id=25 then some ⟨p25,valid25⟩ else none)) else (if id<27 then (if id=26 then some ⟨p26,valid26⟩ else none) else (if id<29 then (if id=27 then some ⟨p27,valid27⟩ else none) else (if id=29 then some ⟨p29,valid29⟩ else none)))))) else (if id<61 then (if id<41 then (if id<35 then (if id<33 then (if id=31 then some ⟨p31,valid31⟩ else none) else (if id=33 then some ⟨p33,valid33⟩ else none)) else (if id<37 then (if id=35 then some ⟨p35,valid35⟩ else none) else (if id<39 then (if id=37 then some ⟨p37,valid37⟩ else none) else (if id=39 then some ⟨p39,valid39⟩ else none)))) else (if id<45 then (if id<43 then (if id=41 then some ⟨p41,valid41⟩ else none) else (if id=43 then some ⟨p43,valid43⟩ else none)) else (if id<47 then (if id=45 then some ⟨p45,valid45⟩ else none) else (if id<57 then (if id=47 then some ⟨p47,valid47⟩ else none) else (if id=57 then some ⟨p57,valid57⟩ else none))))) else (if id<78 then (if id<67 then (if id<66 then (if id=61 then some ⟨p61,valid61⟩ else none) else (if id=66 then some ⟨p66,valid66⟩ else none)) else (if id<69 then (if id=67 then some ⟨p67,valid67⟩ else none) else (if id<76 then (if id=69 then some ⟨p69,valid69⟩ else none) else (if id=76 then some ⟨p76,valid76⟩ else none)))) else (if id<81 then (if id<80 then (if id=78 then some ⟨p78,valid78⟩ else none) else (if id=80 then some ⟨p80,valid80⟩ else none)) else (if id<82 then (if id=81 then some ⟨p81,valid81⟩ else none) else (if id<83 then (if id=82 then some ⟨p82,valid82⟩ else none) else (if id=83 then some ⟨p83,valid83⟩ else none))))))) else (if id<142 then (if id<104 then (if id<93 then (if id<87 then (if id<86 then (if id=85 then some ⟨p85,valid85⟩ else none) else (if id=86 then some ⟨p86,valid86⟩ else none)) else (if id<91 then (if id=87 then some ⟨p87,valid87⟩ else none) else (if id<92 then (if id=91 then some ⟨p91,valid91⟩ else none) else (if id=92 then some ⟨p92,valid92⟩ else none)))) else (if id<96 then (if id<95 then (if id=93 then some ⟨p93,valid93⟩ else none) else (if id=95 then some ⟨p95,valid95⟩ else none)) else (if id<99 then (if id=96 then some ⟨p96,valid96⟩ else none) else (if id<101 then (if id=99 then some ⟨p99,valid99⟩ else none) else (if id=101 then some ⟨p101,valid101⟩ else none))))) else (if id<121 then (if id<115 then (if id<105 then (if id=104 then some ⟨p104,valid104⟩ else none) else (if id=105 then some ⟨p105,valid105⟩ else none)) else (if id<117 then (if id=115 then some ⟨p115,valid115⟩ else none) else (if id<119 then (if id=117 then some ⟨p117,valid117⟩ else none) else (if id=119 then some ⟨p119,valid119⟩ else none)))) else (if id<134 then (if id<129 then (if id=121 then some ⟨p121,valid121⟩ else none) else (if id=129 then some ⟨p129,valid129⟩ else none)) else (if id<138 then (if id=134 then some ⟨p134,valid134⟩ else none) else (if id<140 then (if id=138 then some ⟨p138,valid138⟩ else none) else (if id=140 then some ⟨p140,valid140⟩ else none)))))) else (if id<158 then (if id<153 then (if id<148 then (if id<144 then (if id=142 then some ⟨p142,valid142⟩ else none) else (if id=144 then some ⟨p144,valid144⟩ else none)) else (if id<150 then (if id=148 then some ⟨p148,valid148⟩ else none) else (if id<152 then (if id=150 then some ⟨p150,valid150⟩ else none) else (if id=152 then some ⟨p152,valid152⟩ else none)))) else (if id<155 then (if id<154 then (if id=153 then some ⟨p153,valid153⟩ else none) else (if id=154 then some ⟨p154,valid154⟩ else none)) else (if id<156 then (if id=155 then some ⟨p155,valid155⟩ else none) else (if id<157 then (if id=156 then some ⟨p156,valid156⟩ else none) else (if id=157 then some ⟨p157,valid157⟩ else none))))) else (if id<168 then (if id<162 then (if id<159 then (if id=158 then some ⟨p158,valid158⟩ else none) else (if id=159 then some ⟨p159,valid159⟩ else none)) else (if id<164 then (if id=162 then some ⟨p162,valid162⟩ else none) else (if id<166 then (if id=164 then some ⟨p164,valid164⟩ else none) else (if id=166 then some ⟨p166,valid166⟩ else none)))) else (if id<170 then (if id<169 then (if id=168 then some ⟨p168,valid168⟩ else none) else (if id=169 then some ⟨p169,valid169⟩ else none)) else (if id<171 then (if id=170 then some ⟨p170,valid170⟩ else none) else (if id<172 then (if id=171 then some ⟨p171,valid171⟩ else none) else (if id=172 then some ⟨p172,valid172⟩ else none)))))))) else (if id<348 then (if id<280 then (if id<253 then (if id<197 then (if id<175 then (if id<174 then (if id=173 then some ⟨p173,valid173⟩ else none) else (if id=174 then some ⟨p174,valid174⟩ else none)) else (if id<187 then (if id=175 then some ⟨p175,valid175⟩ else none) else (if id<188 then (if id=187 then some ⟨p187,valid187⟩ else none) else (if id=188 then some ⟨p188,valid188⟩ else none)))) else (if id<236 then (if id<201 then (if id=197 then some ⟨p197,valid197⟩ else none) else (if id=201 then some ⟨p201,valid201⟩ else none)) else (if id<237 then (if id=236 then some ⟨p236,valid236⟩ else none) else (if id<238 then (if id=237 then some ⟨p237,valid237⟩ else none) else (if id=238 then some ⟨p238,valid238⟩ else none))))) else (if id<266 then (if id<261 then (if id<255 then (if id=253 then some ⟨p253,valid253⟩ else none) else (if id=255 then some ⟨p255,valid255⟩ else none)) else (if id<264 then (if id=261 then some ⟨p261,valid261⟩ else none) else (if id<265 then (if id=264 then some ⟨p264,valid264⟩ else none) else (if id=265 then some ⟨p265,valid265⟩ else none)))) else (if id<271 then (if id<267 then (if id=266 then some ⟨p266,valid266⟩ else none) else (if id=267 then some ⟨p267,valid267⟩ else none)) else (if id<274 then (if id=271 then some ⟨p271,valid271⟩ else none) else (if id<277 then (if id=274 then some ⟨p274,valid274⟩ else none) else (if id=277 then some ⟨p277,valid277⟩ else none)))))) else (if id<315 then (if id<297 then (if id<285 then (if id<282 then (if id=280 then some ⟨p280,valid280⟩ else none) else (if id=282 then some ⟨p282,valid282⟩ else none)) else (if id<289 then (if id=285 then some ⟨p285,valid285⟩ else none) else (if id<292 then (if id=289 then some ⟨p289,valid289⟩ else none) else (if id=292 then some ⟨p292,valid292⟩ else none)))) else (if id<305 then (if id<300 then (if id=297 then some ⟨p297,valid297⟩ else none) else (if id=300 then some ⟨p300,valid300⟩ else none)) else (if id<309 then (if id=305 then some ⟨p305,valid305⟩ else none) else (if id<312 then (if id=309 then some ⟨p309,valid309⟩ else none) else (if id=312 then some ⟨p312,valid312⟩ else none))))) else (if id<330 then (if id<321 then (if id<318 then (if id=315 then some ⟨p315,valid315⟩ else none) else (if id=318 then some ⟨p318,valid318⟩ else none)) else (if id<324 then (if id=321 then some ⟨p321,valid321⟩ else none) else (if id<327 then (if id=324 then some ⟨p324,valid324⟩ else none) else (if id=327 then some ⟨p327,valid327⟩ else none)))) else (if id<336 then (if id<333 then (if id=330 then some ⟨p330,valid330⟩ else none) else (if id=333 then some ⟨p333,valid333⟩ else none)) else (if id<342 then (if id=336 then some ⟨p336,valid336⟩ else none) else (if id<345 then (if id=342 then some ⟨p342,valid342⟩ else none) else (if id=345 then some ⟨p345,valid345⟩ else none))))))) else (if id<406 then (if id<376 then (if id<364 then (if id<358 then (if id<351 then (if id=348 then some ⟨p348,valid348⟩ else none) else (if id=351 then some ⟨p351,valid351⟩ else none)) else (if id<360 then (if id=358 then some ⟨p358,valid358⟩ else none) else (if id<362 then (if id=360 then some ⟨p360,valid360⟩ else none) else (if id=362 then some ⟨p362,valid362⟩ else none)))) else (if id<367 then (if id<365 then (if id=364 then some ⟨p364,valid364⟩ else none) else (if id=365 then some ⟨p365,valid365⟩ else none)) else (if id<369 then (if id=367 then some ⟨p367,valid367⟩ else none) else (if id<371 then (if id=369 then some ⟨p369,valid369⟩ else none) else (if id=371 then some ⟨p371,valid371⟩ else none))))) else (if id<391 then (if id<382 then (if id<379 then (if id=376 then some ⟨p376,valid376⟩ else none) else (if id=379 then some ⟨p379,valid379⟩ else none)) else (if id<385 then (if id=382 then some ⟨p382,valid382⟩ else none) else (if id<388 then (if id=385 then some ⟨p385,valid385⟩ else none) else (if id=388 then some ⟨p388,valid388⟩ else none)))) else (if id<397 then (if id<394 then (if id=391 then some ⟨p391,valid391⟩ else none) else (if id=394 then some ⟨p394,valid394⟩ else none)) else (if id<400 then (if id=397 then some ⟨p397,valid397⟩ else none) else (if id<403 then (if id=400 then some ⟨p400,valid400⟩ else none) else (if id=403 then some ⟨p403,valid403⟩ else none)))))) else (if id<440 then (if id<418 then (if id<412 then (if id<409 then (if id=406 then some ⟨p406,valid406⟩ else none) else (if id=409 then some ⟨p409,valid409⟩ else none)) else (if id<414 then (if id=412 then some ⟨p412,valid412⟩ else none) else (if id<416 then (if id=414 then some ⟨p414,valid414⟩ else none) else (if id=416 then some ⟨p416,valid416⟩ else none)))) else (if id<431 then (if id<421 then (if id=418 then some ⟨p418,valid418⟩ else none) else (if id=421 then some ⟨p421,valid421⟩ else none)) else (if id<434 then (if id=431 then some ⟨p431,valid431⟩ else none) else (if id<437 then (if id=434 then some ⟨p434,valid434⟩ else none) else (if id=437 then some ⟨p437,valid437⟩ else none))))) else (if id<447 then (if id<444 then (if id<443 then (if id=440 then some ⟨p440,valid440⟩ else none) else (if id=443 then some ⟨p443,valid443⟩ else none)) else (if id<445 then (if id=444 then some ⟨p444,valid444⟩ else none) else (if id<446 then (if id=445 then some ⟨p445,valid445⟩ else none) else (if id=446 then some ⟨p446,valid446⟩ else none)))) else (if id<453 then (if id<450 then (if id=447 then some ⟨p447,valid447⟩ else none) else (if id=450 then some ⟨p450,valid450⟩ else none)) else (if id<456 then (if id=453 then some ⟨p453,valid453⟩ else none) else (if id<459 then (if id=456 then some ⟨p456,valid456⟩ else none) else (if id=459 then some ⟨p459,valid459⟩ else none))))))))) else (if id<699 then (if id<577 then (if id<522 then (if id<500 then (if id<486 then (if id<477 then (if id<474 then (if id=473 then some ⟨p473,valid473⟩ else none) else (if id=474 then some ⟨p474,valid474⟩ else none)) else (if id<480 then (if id=477 then some ⟨p477,valid477⟩ else none) else (if id<483 then (if id=480 then some ⟨p480,valid480⟩ else none) else (if id=483 then some ⟨p483,valid483⟩ else none)))) else (if id<495 then (if id<492 then (if id=486 then some ⟨p486,valid486⟩ else none) else (if id=492 then some ⟨p492,valid492⟩ else none)) else (if id<496 then (if id=495 then some ⟨p495,valid495⟩ else none) else (if id<498 then (if id=496 then some ⟨p496,valid496⟩ else none) else (if id=498 then some ⟨p498,valid498⟩ else none))))) else (if id<509 then (if id<504 then (if id<502 then (if id=500 then some ⟨p500,valid500⟩ else none) else (if id=502 then some ⟨p502,valid502⟩ else none)) else (if id<507 then (if id=504 then some ⟨p504,valid504⟩ else none) else (if id<508 then (if id=507 then some ⟨p507,valid507⟩ else none) else (if id=508 then some ⟨p508,valid508⟩ else none)))) else (if id<512 then (if id<511 then (if id=509 then some ⟨p509,valid509⟩ else none) else (if id=511 then some ⟨p511,valid511⟩ else none)) else (if id<514 then (if id=512 then some ⟨p512,valid512⟩ else none) else (if id<517 then (if id=514 then some ⟨p514,valid514⟩ else none) else (if id=517 then some ⟨p517,valid517⟩ else none)))))) else (if id<547 then (if id<537 then (if id<524 then (if id<523 then (if id=522 then some ⟨p522,valid522⟩ else none) else (if id=523 then some ⟨p523,valid523⟩ else none)) else (if id<528 then (if id=524 then some ⟨p524,valid524⟩ else none) else (if id<533 then (if id=528 then some ⟨p528,valid528⟩ else none) else (if id=533 then some ⟨p533,valid533⟩ else none)))) else (if id<541 then (if id<540 then (if id=537 then some ⟨p537,valid537⟩ else none) else (if id=540 then some ⟨p540,valid540⟩ else none)) else (if id<544 then (if id=541 then some ⟨p541,valid541⟩ else none) else (if id<546 then (if id=544 then some ⟨p544,valid544⟩ else none) else (if id=546 then some ⟨p546,valid546⟩ else none))))) else (if id<554 then (if id<551 then (if id<549 then (if id=547 then some ⟨p547,valid547⟩ else none) else (if id=549 then some ⟨p549,valid549⟩ else none)) else (if id<552 then (if id=551 then some ⟨p551,valid551⟩ else none) else (if id<553 then (if id=552 then some ⟨p552,valid552⟩ else none) else (if id=553 then some ⟨p553,valid553⟩ else none)))) else (if id<560 then (if id<557 then (if id=554 then some ⟨p554,valid554⟩ else none) else (if id=557 then some ⟨p557,valid557⟩ else none)) else (if id<568 then (if id=560 then some ⟨p560,valid560⟩ else none) else (if id<572 then (if id=568 then some ⟨p568,valid568⟩ else none) else (if id=572 then some ⟨p572,valid572⟩ else none))))))) else (if id<643 then (if id<612 then (if id<596 then (if id<585 then (if id<581 then (if id=577 then some ⟨p577,valid577⟩ else none) else (if id=581 then some ⟨p581,valid581⟩ else none)) else (if id<586 then (if id=585 then some ⟨p585,valid585⟩ else none) else (if id<590 then (if id=586 then some ⟨p586,valid586⟩ else none) else (if id=590 then some ⟨p590,valid590⟩ else none)))) else (if id<603 then (if id<600 then (if id=596 then some ⟨p596,valid596⟩ else none) else (if id=600 then some ⟨p600,valid600⟩ else none)) else (if id<606 then (if id=603 then some ⟨p603,valid603⟩ else none) else (if id<611 then (if id=606 then some ⟨p606,valid606⟩ else none) else (if id=611 then some ⟨p611,valid611⟩ else none))))) else (if id<637 then (if id<634 then (if id<614 then (if id=612 then some ⟨p612,valid612⟩ else none) else (if id=614 then some ⟨p614,valid614⟩ else none)) else (if id<635 then (if id=634 then some ⟨p634,valid634⟩ else none) else (if id<636 then (if id=635 then some ⟨p635,valid635⟩ else none) else (if id=636 then some ⟨p636,valid636⟩ else none)))) else (if id<640 then (if id<639 then (if id=637 then some ⟨p637,valid637⟩ else none) else (if id=639 then some ⟨p639,valid639⟩ else none)) else (if id<641 then (if id=640 then some ⟨p640,valid640⟩ else none) else (if id<642 then (if id=641 then some ⟨p641,valid641⟩ else none) else (if id=642 then some ⟨p642,valid642⟩ else none)))))) else (if id<667 then (if id<648 then (if id<645 then (if id<644 then (if id=643 then some ⟨p643,valid643⟩ else none) else (if id=644 then some ⟨p644,valid644⟩ else none)) else (if id<646 then (if id=645 then some ⟨p645,valid645⟩ else none) else (if id<647 then (if id=646 then some ⟨p646,valid646⟩ else none) else (if id=647 then some ⟨p647,valid647⟩ else none)))) else (if id<652 then (if id<651 then (if id=648 then some ⟨p648,valid648⟩ else none) else (if id=651 then some ⟨p651,valid651⟩ else none)) else (if id<653 then (if id=652 then some ⟨p652,valid652⟩ else none) else (if id<654 then (if id=653 then some ⟨p653,valid653⟩ else none) else (if id=654 then some ⟨p654,valid654⟩ else none))))) else (if id<680 then (if id<670 then (if id<668 then (if id=667 then some ⟨p667,valid667⟩ else none) else (if id=668 then some ⟨p668,valid668⟩ else none)) else (if id<671 then (if id=670 then some ⟨p670,valid670⟩ else none) else (if id<677 then (if id=671 then some ⟨p671,valid671⟩ else none) else (if id=677 then some ⟨p677,valid677⟩ else none)))) else (if id<686 then (if id<683 then (if id=680 then some ⟨p680,valid680⟩ else none) else (if id=683 then some ⟨p683,valid683⟩ else none)) else (if id<693 then (if id=686 then some ⟨p686,valid686⟩ else none) else (if id<696 then (if id=693 then some ⟨p693,valid693⟩ else none) else (if id=696 then some ⟨p696,valid696⟩ else none)))))))) else (if id<839 then (if id<757 then (if id<740 then (if id<721 then (if id<715 then (if id<702 then (if id=699 then some ⟨p699,valid699⟩ else none) else (if id=702 then some ⟨p702,valid702⟩ else none)) else (if id<717 then (if id=715 then some ⟨p715,valid715⟩ else none) else (if id<719 then (if id=717 then some ⟨p717,valid717⟩ else none) else (if id=719 then some ⟨p719,valid719⟩ else none)))) else (if id<735 then (if id<734 then (if id=721 then some ⟨p721,valid721⟩ else none) else (if id=734 then some ⟨p734,valid734⟩ else none)) else (if id<737 then (if id=735 then some ⟨p735,valid735⟩ else none) else (if id<739 then (if id=737 then some ⟨p737,valid737⟩ else none) else (if id=739 then some ⟨p739,valid739⟩ else none))))) else (if id<748 then (if id<742 then (if id<741 then (if id=740 then some ⟨p740,valid740⟩ else none) else (if id=741 then some ⟨p741,valid741⟩ else none)) else (if id<744 then (if id=742 then some ⟨p742,valid742⟩ else none) else (if id<746 then (if id=744 then some ⟨p744,valid744⟩ else none) else (if id=746 then some ⟨p746,valid746⟩ else none)))) else (if id<752 then (if id<750 then (if id=748 then some ⟨p748,valid748⟩ else none) else (if id=750 then some ⟨p750,valid750⟩ else none)) else (if id<754 then (if id=752 then some ⟨p752,valid752⟩ else none) else (if id<756 then (if id=754 then some ⟨p754,valid754⟩ else none) else (if id=756 then some ⟨p756,valid756⟩ else none)))))) else (if id<787 then (if id<770 then (if id<761 then (if id<759 then (if id=757 then some ⟨p757,valid757⟩ else none) else (if id=759 then some ⟨p759,valid759⟩ else none)) else (if id<763 then (if id=761 then some ⟨p761,valid761⟩ else none) else (if id<767 then (if id=763 then some ⟨p763,valid763⟩ else none) else (if id=767 then some ⟨p767,valid767⟩ else none)))) else (if id<781 then (if id<772 then (if id=770 then some ⟨p770,valid770⟩ else none) else (if id=772 then some ⟨p772,valid772⟩ else none)) else (if id<783 then (if id=781 then some ⟨p781,valid781⟩ else none) else (if id<786 then (if id=783 then some ⟨p783,valid783⟩ else none) else (if id=786 then some ⟨p786,valid786⟩ else none))))) else (if id<828 then (if id<817 then (if id<815 then (if id=787 then some ⟨p787,valid787⟩ else none) else (if id=815 then some ⟨p815,valid815⟩ else none)) else (if id<819 then (if id=817 then some ⟨p817,valid817⟩ else none) else (if id<821 then (if id=819 then some ⟨p819,valid819⟩ else none) else (if id=821 then some ⟨p821,valid821⟩ else none)))) else (if id<832 then (if id<830 then (if id=828 then some ⟨p828,valid828⟩ else none) else (if id=830 then some ⟨p830,valid830⟩ else none)) else (if id<834 then (if id=832 then some ⟨p832,valid832⟩ else none) else (if id<837 then (if id=834 then some ⟨p834,valid834⟩ else none) else (if id=837 then some ⟨p837,valid837⟩ else none))))))) else (if id<899 then (if id<877 then (if id<850 then (if id<843 then (if id<841 then (if id=839 then some ⟨p839,valid839⟩ else none) else (if id=841 then some ⟨p841,valid841⟩ else none)) else (if id<846 then (if id=843 then some ⟨p843,valid843⟩ else none) else (if id<848 then (if id=846 then some ⟨p846,valid846⟩ else none) else (if id=848 then some ⟨p848,valid848⟩ else none)))) else (if id<871 then (if id<852 then (if id=850 then some ⟨p850,valid850⟩ else none) else (if id=852 then some ⟨p852,valid852⟩ else none)) else (if id<873 then (if id=871 then some ⟨p871,valid871⟩ else none) else (if id<875 then (if id=873 then some ⟨p873,valid873⟩ else none) else (if id=875 then some ⟨p875,valid875⟩ else none))))) else (if id<887 then (if id<881 then (if id<879 then (if id=877 then some ⟨p877,valid877⟩ else none) else (if id=879 then some ⟨p879,valid879⟩ else none)) else (if id<883 then (if id=881 then some ⟨p881,valid881⟩ else none) else (if id<885 then (if id=883 then some ⟨p883,valid883⟩ else none) else (if id=885 then some ⟨p885,valid885⟩ else none)))) else (if id<890 then (if id<888 then (if id=887 then some ⟨p887,valid887⟩ else none) else (if id=888 then some ⟨p888,valid888⟩ else none)) else (if id<894 then (if id=890 then some ⟨p890,valid890⟩ else none) else (if id<896 then (if id=894 then some ⟨p894,valid894⟩ else none) else (if id=896 then some ⟨p896,valid896⟩ else none)))))) else (if id<916 then (if id<911 then (if id<902 then (if id<900 then (if id=899 then some ⟨p899,valid899⟩ else none) else (if id=900 then some ⟨p900,valid900⟩ else none)) else (if id<909 then (if id=902 then some ⟨p902,valid902⟩ else none) else (if id<910 then (if id=909 then some ⟨p909,valid909⟩ else none) else (if id=910 then some ⟨p910,valid910⟩ else none)))) else (if id<913 then (if id<912 then (if id=911 then some ⟨p911,valid911⟩ else none) else (if id=912 then some ⟨p912,valid912⟩ else none)) else (if id<914 then (if id=913 then some ⟨p913,valid913⟩ else none) else (if id<915 then (if id=914 then some ⟨p914,valid914⟩ else none) else (if id=915 then some ⟨p915,valid915⟩ else none))))) else (if id<931 then (if id<923 then (if id<920 then (if id=916 then some ⟨p916,valid916⟩ else none) else (if id=920 then some ⟨p920,valid920⟩ else none)) else (if id<926 then (if id=923 then some ⟨p923,valid923⟩ else none) else (if id<929 then (if id=926 then some ⟨p926,valid926⟩ else none) else (if id=929 then some ⟨p929,valid929⟩ else none)))) else (if id<937 then (if id<934 then (if id=931 then some ⟨p931,valid931⟩ else none) else (if id=934 then some ⟨p934,valid934⟩ else none)) else (if id<940 then (if id=937 then some ⟨p937,valid937⟩ else none) else (if id<944 then (if id=940 then some ⟨p940,valid940⟩ else none) else (if id=944 then some ⟨p944,valid944⟩ else none))))))))))⟩

open CriticalRayCertificate.DegreeEight in
def critical : CriticalBank := fun id =>
  (if id<716 then (if id<419 then (if id<349 then (if id<319 then (if id<301 then (if id<293 then (if id<290 then (if id=281 then some ⟨row281,CriticalRayCertificate.DegreeEight.valid281⟩ else none) else (if id=290 then some ⟨row290,CriticalRayCertificate.DegreeEight.valid290⟩ else none)) else (if id<298 then (if id=293 then some ⟨row293,CriticalRayCertificate.DegreeEight.valid293⟩ else none) else (if id=298 then some ⟨row298,CriticalRayCertificate.DegreeEight.valid298⟩ else none))) else (if id<313 then (if id<310 then (if id=301 then some ⟨row301,CriticalRayCertificate.DegreeEight.valid301⟩ else none) else (if id=310 then some ⟨row310,CriticalRayCertificate.DegreeEight.valid310⟩ else none)) else (if id<316 then (if id=313 then some ⟨row313,CriticalRayCertificate.DegreeEight.valid313⟩ else none) else (if id=316 then some ⟨row316,CriticalRayCertificate.DegreeEight.valid316⟩ else none)))) else (if id<331 then (if id<325 then (if id<322 then (if id=319 then some ⟨row319,CriticalRayCertificate.DegreeEight.valid319⟩ else none) else (if id=322 then some ⟨row322,CriticalRayCertificate.DegreeEight.valid322⟩ else none)) else (if id<328 then (if id=325 then some ⟨row325,CriticalRayCertificate.DegreeEight.valid325⟩ else none) else (if id=328 then some ⟨row328,CriticalRayCertificate.DegreeEight.valid328⟩ else none))) else (if id<337 then (if id<334 then (if id=331 then some ⟨row331,CriticalRayCertificate.DegreeEight.valid331⟩ else none) else (if id=334 then some ⟨row334,CriticalRayCertificate.DegreeEight.valid334⟩ else none)) else (if id<340 then (if id=337 then some ⟨row337,CriticalRayCertificate.DegreeEight.valid337⟩ else none) else (if id<346 then (if id=340 then some ⟨row340,CriticalRayCertificate.DegreeEight.valid340⟩ else none) else (if id=346 then some ⟨row346,CriticalRayCertificate.DegreeEight.valid346⟩ else none)))))) else (if id<374 then (if id<359 then (if id<355 then (if id<352 then (if id=349 then some ⟨row349,CriticalRayCertificate.DegreeEight.valid349⟩ else none) else (if id=352 then some ⟨row352,CriticalRayCertificate.DegreeEight.valid352⟩ else none)) else (if id<356 then (if id=355 then some ⟨row355,CriticalRayCertificate.DegreeEight.valid355⟩ else none) else (if id=356 then some ⟨row356,CriticalRayCertificate.DegreeEight.valid356⟩ else none))) else (if id<368 then (if id<363 then (if id=359 then some ⟨row359,CriticalRayCertificate.DegreeEight.valid359⟩ else none) else (if id=363 then some ⟨row363,CriticalRayCertificate.DegreeEight.valid363⟩ else none)) else (if id<372 then (if id=368 then some ⟨row368,CriticalRayCertificate.DegreeEight.valid368⟩ else none) else (if id<373 then (if id=372 then some ⟨row372,CriticalRayCertificate.DegreeEight.valid372⟩ else none) else (if id=373 then some ⟨row373,CriticalRayCertificate.DegreeEight.valid373⟩ else none))))) else (if id<398 then (if id<392 then (if id<389 then (if id=374 then some ⟨row374,CriticalRayCertificate.DegreeEight.valid374⟩ else none) else (if id=389 then some ⟨row389,CriticalRayCertificate.DegreeEight.valid389⟩ else none)) else (if id<395 then (if id=392 then some ⟨row392,CriticalRayCertificate.DegreeEight.valid392⟩ else none) else (if id=395 then some ⟨row395,CriticalRayCertificate.DegreeEight.valid395⟩ else none))) else (if id<404 then (if id<401 then (if id=398 then some ⟨row398,CriticalRayCertificate.DegreeEight.valid398⟩ else none) else (if id=401 then some ⟨row401,CriticalRayCertificate.DegreeEight.valid401⟩ else none)) else (if id<413 then (if id=404 then some ⟨row404,CriticalRayCertificate.DegreeEight.valid404⟩ else none) else (if id<417 then (if id=413 then some ⟨row413,CriticalRayCertificate.DegreeEight.valid413⟩ else none) else (if id=417 then some ⟨row417,CriticalRayCertificate.DegreeEight.valid417⟩ else none))))))) else (if id<624 then (if id<465 then (if id<427 then (if id<424 then (if id<420 then (if id=419 then some ⟨row419,CriticalRayCertificate.DegreeEight.valid419⟩ else none) else (if id=420 then some ⟨row420,CriticalRayCertificate.DegreeEight.valid420⟩ else none)) else (if id<425 then (if id=424 then some ⟨row424,CriticalRayCertificate.DegreeEight.valid424⟩ else none) else (if id=425 then some ⟨row425,CriticalRayCertificate.DegreeEight.valid425⟩ else none))) else (if id<429 then (if id<428 then (if id=427 then some ⟨row427,CriticalRayCertificate.DegreeEight.valid427⟩ else none) else (if id=428 then some ⟨row428,CriticalRayCertificate.DegreeEight.valid428⟩ else none)) else (if id<438 then (if id=429 then some ⟨row429,CriticalRayCertificate.DegreeEight.valid429⟩ else none) else (if id<442 then (if id=438 then some ⟨row438,CriticalRayCertificate.DegreeEight.valid438⟩ else none) else (if id=442 then some ⟨row442,CriticalRayCertificate.DegreeEight.valid442⟩ else none))))) else (if id<503 then (if id<476 then (if id<472 then (if id=465 then some ⟨row465,CriticalRayCertificate.DegreeEight.valid465⟩ else none) else (if id=472 then some ⟨row472,CriticalRayCertificate.DegreeEight.valid472⟩ else none)) else (if id<499 then (if id=476 then some ⟨row476,CriticalRayCertificate.DegreeEight.valid476⟩ else none) else (if id=499 then some ⟨row499,CriticalRayCertificate.DegreeEight.valid499⟩ else none))) else (if id<620 then (if id<619 then (if id=503 then some ⟨row503,CriticalRayCertificate.DegreeEight.valid503⟩ else none) else (if id=619 then some ⟨row619,CriticalRayCertificate.DegreeEight.valid619⟩ else none)) else (if id<621 then (if id=620 then some ⟨row620,CriticalRayCertificate.DegreeEight.valid620⟩ else none) else (if id<623 then (if id=621 then some ⟨row621,CriticalRayCertificate.DegreeEight.valid621⟩ else none) else (if id=623 then some ⟨row623,CriticalRayCertificate.DegreeEight.valid623⟩ else none)))))) else (if id<663 then (if id<631 then (if id<628 then (if id<627 then (if id=624 then some ⟨row624,CriticalRayCertificate.DegreeEight.valid624⟩ else none) else (if id=627 then some ⟨row627,CriticalRayCertificate.DegreeEight.valid627⟩ else none)) else (if id<629 then (if id=628 then some ⟨row628,CriticalRayCertificate.DegreeEight.valid628⟩ else none) else (if id=629 then some ⟨row629,CriticalRayCertificate.DegreeEight.valid629⟩ else none))) else (if id<659 then (if id<658 then (if id=631 then some ⟨row631,CriticalRayCertificate.DegreeEight.valid631⟩ else none) else (if id=658 then some ⟨row658,CriticalRayCertificate.DegreeEight.valid658⟩ else none)) else (if id<660 then (if id=659 then some ⟨row659,CriticalRayCertificate.DegreeEight.valid659⟩ else none) else (if id<662 then (if id=660 then some ⟨row660,CriticalRayCertificate.DegreeEight.valid660⟩ else none) else (if id=662 then some ⟨row662,CriticalRayCertificate.DegreeEight.valid662⟩ else none))))) else (if id<672 then (if id<665 then (if id<664 then (if id=663 then some ⟨row663,CriticalRayCertificate.DegreeEight.valid663⟩ else none) else (if id=664 then some ⟨row664,CriticalRayCertificate.DegreeEight.valid664⟩ else none)) else (if id<669 then (if id=665 then some ⟨row665,CriticalRayCertificate.DegreeEight.valid665⟩ else none) else (if id=669 then some ⟨row669,CriticalRayCertificate.DegreeEight.valid669⟩ else none))) else (if id<710 then (if id<708 then (if id=672 then some ⟨row672,CriticalRayCertificate.DegreeEight.valid672⟩ else none) else (if id=708 then some ⟨row708,CriticalRayCertificate.DegreeEight.valid708⟩ else none)) else (if id<712 then (if id=710 then some ⟨row710,CriticalRayCertificate.DegreeEight.valid710⟩ else none) else (if id<713 then (if id=712 then some ⟨row712,CriticalRayCertificate.DegreeEight.valid712⟩ else none) else (if id=713 then some ⟨row713,CriticalRayCertificate.DegreeEight.valid713⟩ else none)))))))) else (if id<793 then (if id<760 then (if id<729 then (if id<724 then (if id<722 then (if id<720 then (if id=716 then some ⟨row716,CriticalRayCertificate.DegreeEight.valid716⟩ else none) else (if id=720 then some ⟨row720,CriticalRayCertificate.DegreeEight.valid720⟩ else none)) else (if id<723 then (if id=722 then some ⟨row722,CriticalRayCertificate.DegreeEight.valid722⟩ else none) else (if id=723 then some ⟨row723,CriticalRayCertificate.DegreeEight.valid723⟩ else none))) else (if id<726 then (if id<725 then (if id=724 then some ⟨row724,CriticalRayCertificate.DegreeEight.valid724⟩ else none) else (if id=725 then some ⟨row725,CriticalRayCertificate.DegreeEight.valid725⟩ else none)) else (if id<727 then (if id=726 then some ⟨row726,CriticalRayCertificate.DegreeEight.valid726⟩ else none) else (if id<728 then (if id=727 then some ⟨row727,CriticalRayCertificate.DegreeEight.valid727⟩ else none) else (if id=728 then some ⟨row728,CriticalRayCertificate.DegreeEight.valid728⟩ else none))))) else (if id<733 then (if id<731 then (if id<730 then (if id=729 then some ⟨row729,CriticalRayCertificate.DegreeEight.valid729⟩ else none) else (if id=730 then some ⟨row730,CriticalRayCertificate.DegreeEight.valid730⟩ else none)) else (if id<732 then (if id=731 then some ⟨row731,CriticalRayCertificate.DegreeEight.valid731⟩ else none) else (if id=732 then some ⟨row732,CriticalRayCertificate.DegreeEight.valid732⟩ else none))) else (if id<745 then (if id<738 then (if id=733 then some ⟨row733,CriticalRayCertificate.DegreeEight.valid733⟩ else none) else (if id=738 then some ⟨row738,CriticalRayCertificate.DegreeEight.valid738⟩ else none)) else (if id<751 then (if id=745 then some ⟨row745,CriticalRayCertificate.DegreeEight.valid745⟩ else none) else (if id<755 then (if id=751 then some ⟨row751,CriticalRayCertificate.DegreeEight.valid751⟩ else none) else (if id=755 then some ⟨row755,CriticalRayCertificate.DegreeEight.valid755⟩ else none)))))) else (if id<778 then (if id<771 then (if id<765 then (if id<764 then (if id=760 then some ⟨row760,CriticalRayCertificate.DegreeEight.valid760⟩ else none) else (if id=764 then some ⟨row764,CriticalRayCertificate.DegreeEight.valid764⟩ else none)) else (if id<768 then (if id=765 then some ⟨row765,CriticalRayCertificate.DegreeEight.valid765⟩ else none) else (if id=768 then some ⟨row768,CriticalRayCertificate.DegreeEight.valid768⟩ else none))) else (if id<774 then (if id<773 then (if id=771 then some ⟨row771,CriticalRayCertificate.DegreeEight.valid771⟩ else none) else (if id=773 then some ⟨row773,CriticalRayCertificate.DegreeEight.valid773⟩ else none)) else (if id<775 then (if id=774 then some ⟨row774,CriticalRayCertificate.DegreeEight.valid774⟩ else none) else (if id<776 then (if id=775 then some ⟨row775,CriticalRayCertificate.DegreeEight.valid775⟩ else none) else (if id=776 then some ⟨row776,CriticalRayCertificate.DegreeEight.valid776⟩ else none))))) else (if id<788 then (if id<780 then (if id<779 then (if id=778 then some ⟨row778,CriticalRayCertificate.DegreeEight.valid778⟩ else none) else (if id=779 then some ⟨row779,CriticalRayCertificate.DegreeEight.valid779⟩ else none)) else (if id<784 then (if id=780 then some ⟨row780,CriticalRayCertificate.DegreeEight.valid780⟩ else none) else (if id=784 then some ⟨row784,CriticalRayCertificate.DegreeEight.valid784⟩ else none))) else (if id<790 then (if id<789 then (if id=788 then some ⟨row788,CriticalRayCertificate.DegreeEight.valid788⟩ else none) else (if id=789 then some ⟨row789,CriticalRayCertificate.DegreeEight.valid789⟩ else none)) else (if id<791 then (if id=790 then some ⟨row790,CriticalRayCertificate.DegreeEight.valid790⟩ else none) else (if id<792 then (if id=791 then some ⟨row791,CriticalRayCertificate.DegreeEight.valid791⟩ else none) else (if id=792 then some ⟨row792,CriticalRayCertificate.DegreeEight.valid792⟩ else none))))))) else (if id<851 then (if id<818 then (if id<808 then (if id<804 then (if id<802 then (if id=793 then some ⟨row793,CriticalRayCertificate.DegreeEight.valid793⟩ else none) else (if id=802 then some ⟨row802,CriticalRayCertificate.DegreeEight.valid802⟩ else none)) else (if id<807 then (if id=804 then some ⟨row804,CriticalRayCertificate.DegreeEight.valid804⟩ else none) else (if id=807 then some ⟨row807,CriticalRayCertificate.DegreeEight.valid807⟩ else none))) else (if id<811 then (if id<810 then (if id=808 then some ⟨row808,CriticalRayCertificate.DegreeEight.valid808⟩ else none) else (if id=810 then some ⟨row810,CriticalRayCertificate.DegreeEight.valid810⟩ else none)) else (if id<812 then (if id=811 then some ⟨row811,CriticalRayCertificate.DegreeEight.valid811⟩ else none) else (if id<813 then (if id=812 then some ⟨row812,CriticalRayCertificate.DegreeEight.valid812⟩ else none) else (if id=813 then some ⟨row813,CriticalRayCertificate.DegreeEight.valid813⟩ else none))))) else (if id<831 then (if id<826 then (if id<822 then (if id=818 then some ⟨row818,CriticalRayCertificate.DegreeEight.valid818⟩ else none) else (if id=822 then some ⟨row822,CriticalRayCertificate.DegreeEight.valid822⟩ else none)) else (if id<827 then (if id=826 then some ⟨row826,CriticalRayCertificate.DegreeEight.valid826⟩ else none) else (if id=827 then some ⟨row827,CriticalRayCertificate.DegreeEight.valid827⟩ else none))) else (if id<840 then (if id<835 then (if id=831 then some ⟨row831,CriticalRayCertificate.DegreeEight.valid831⟩ else none) else (if id=835 then some ⟨row835,CriticalRayCertificate.DegreeEight.valid835⟩ else none)) else (if id<844 then (if id=840 then some ⟨row840,CriticalRayCertificate.DegreeEight.valid840⟩ else none) else (if id<847 then (if id=844 then some ⟨row844,CriticalRayCertificate.DegreeEight.valid844⟩ else none) else (if id=847 then some ⟨row847,CriticalRayCertificate.DegreeEight.valid847⟩ else none)))))) else (if id<876 then (if id<862 then (if id<858 then (if id<856 then (if id=851 then some ⟨row851,CriticalRayCertificate.DegreeEight.valid851⟩ else none) else (if id=856 then some ⟨row856,CriticalRayCertificate.DegreeEight.valid856⟩ else none)) else (if id<860 then (if id=858 then some ⟨row858,CriticalRayCertificate.DegreeEight.valid858⟩ else none) else (if id=860 then some ⟨row860,CriticalRayCertificate.DegreeEight.valid860⟩ else none))) else (if id<867 then (if id<865 then (if id=862 then some ⟨row862,CriticalRayCertificate.DegreeEight.valid862⟩ else none) else (if id=865 then some ⟨row865,CriticalRayCertificate.DegreeEight.valid865⟩ else none)) else (if id<869 then (if id=867 then some ⟨row867,CriticalRayCertificate.DegreeEight.valid867⟩ else none) else (if id<872 then (if id=869 then some ⟨row869,CriticalRayCertificate.DegreeEight.valid869⟩ else none) else (if id=872 then some ⟨row872,CriticalRayCertificate.DegreeEight.valid872⟩ else none))))) else (if id<893 then (if id<884 then (if id<880 then (if id=876 then some ⟨row876,CriticalRayCertificate.DegreeEight.valid876⟩ else none) else (if id=880 then some ⟨row880,CriticalRayCertificate.DegreeEight.valid880⟩ else none)) else (if id<889 then (if id=884 then some ⟨row884,CriticalRayCertificate.DegreeEight.valid884⟩ else none) else (if id=889 then some ⟨row889,CriticalRayCertificate.DegreeEight.valid889⟩ else none))) else (if id<901 then (if id<895 then (if id=893 then some ⟨row893,CriticalRayCertificate.DegreeEight.valid893⟩ else none) else (if id=895 then some ⟨row895,CriticalRayCertificate.DegreeEight.valid895⟩ else none)) else (if id<903 then (if id=901 then some ⟨row901,CriticalRayCertificate.DegreeEight.valid901⟩ else none) else (if id<904 then (if id=903 then some ⟨row903,CriticalRayCertificate.DegreeEight.valid903⟩ else none) else (if id=904 then some ⟨row904,CriticalRayCertificate.DegreeEight.valid904⟩ else none)))))))))

end Borcea.LowDegreeCover.SmallIndex8
