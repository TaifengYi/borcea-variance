import Borcea.Degree22Ordinary.Table
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.LowDegreeSupportPath

namespace Borcea.LowDegreeCover.SmallIndex22
open FiniteCells FiniteExclusions FiniteExclusions.OrdinaryAngular

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private theorem extract (id : ℕ) (p : TraceProfile)
    (h : (Degree22Ordinary.rawEntry id).map (fun r => r.p) = some p) : OrdinaryEvidence p Degree22Ordinary.domain := by
  cases e : Degree22Ordinary.rawEntry id with
  | none => simp [e] at h
  | some row =>
    have eq : row.p = p := by simpa [e] using h
    exact eq ▸ row.checked

private def p0 : TraceProfile := ⟨⟨11, 7, (5005/16384), (22593/65536), (23753/65536), (-427134460/10000000000), ⟨(65/64), (17/16)⟩⟩, 0, 22, 20⟩
private theorem valid0 : OrdinaryEvidence p0 Degree22Ordinary.domain := extract 0 p0 rfl

private def p1 : TraceProfile := ⟨⟨11, 7, (10311/32768), (11279/32768), (23145/65536), (-205211702/10000000000), ⟨(67/64), (35/32)⟩⟩, 0, 22, 20⟩
private theorem valid1 : OrdinaryEvidence p1 Degree22Ordinary.domain := extract 1 p1 rfl

private def p2 : TraceProfile := ⟨⟨11, 7, (10763/32768), (2809/8192), (11129/32768), (147657126/10000000000), ⟨(35/32), (73/64)⟩⟩, 0, 22, 20⟩
private theorem valid2 : OrdinaryEvidence p2 Degree22Ordinary.domain := extract 2 p2 rfl

private def p3 : TraceProfile := ⟨⟨11, 7, (1383/4096), (22395/65536), (21685/65536), (381762014/10000000000), ⟨(9/8), (75/64)⟩⟩, 0, 22, 20⟩
private theorem valid3 : OrdinaryEvidence p3 Degree22Ordinary.domain := extract 3 p3 rfl

private def p4 : TraceProfile := ⟨⟨11, 7, (23031/65536), (22255/65536), (20851/65536), (733057293/10000000000), ⟨(75/64), (39/32)⟩⟩, 0, 22, 20⟩
private theorem valid4 : OrdinaryEvidence p4 Degree22Ordinary.domain := extract 4 p4 rfl

private def p5 : TraceProfile := ⟨⟨11, 7, (23633/65536), (22147/65536), (20313/65536), (966555332/10000000000), ⟨(77/64), (5/4)⟩⟩, 0, 22, 20⟩
private theorem valid5 : OrdinaryEvidence p5 Degree22Ordinary.domain := extract 5 p5 rfl

private def p6 : TraceProfile := ⟨⟨11, 7, (18367/65536), (14383/65536), (16985/32768), (-3919117026/10000000000), ⟨(35/64), (19/32)⟩⟩, 0, 22, 20⟩
private theorem valid6 : OrdinaryEvidence p6 Degree22Ordinary.domain := extract 6 p6 rfl

private def p7 : TraceProfile := ⟨⟨11, 7, (19373/65536), (3691/16384), (8319/16384), (-3710150566/10000000000), ⟨(37/64), (5/8)⟩⟩, 0, 22, 20⟩
private theorem valid7 : OrdinaryEvidence p7 Degree22Ordinary.domain := extract 7 p7 rfl

private def p8 : TraceProfile := ⟨⟨11, 7, (11591/65536), (9987/32768), (8319/16384), (-3512789165/10000000000), ⟨(37/64), (5/8)⟩⟩, 0, 22, 20⟩
private theorem valid8 : OrdinaryEvidence p8 Degree22Ordinary.domain := extract 8 p8 rfl

private def p9 : TraceProfile := ⟨⟨11, 7, (10989/65536), (4865/16384), (16985/32768), (-3727425938/10000000000), ⟨(35/64), (19/32)⟩⟩, 0, 22, 20⟩
private theorem valid9 : OrdinaryEvidence p9 Degree22Ordinary.domain := extract 9 p9 rfl

private def p10 : TraceProfile := ⟨⟨11, 7, (8303/65536), (505/4096), (39851/65536), (-5591602619/10000000000), ⟨(15/64), (9/32)⟩⟩, 0, 22, 20⟩
private theorem valid10 : OrdinaryEvidence p10 Degree22Ordinary.domain := extract 10 p10 rfl

private def p12 : TraceProfile := ⟨⟨11, 7, (13335/65536), (5907/32768), (9309/16384), (-4863581514/10000000000), ⟨(25/64), (7/16)⟩⟩, 0, 22, 20⟩
private theorem valid12 : OrdinaryEvidence p12 Degree22Ordinary.domain := extract 12 p12 rfl

private def p13 : TraceProfile := ⟨⟨11, 7, (14341/65536), (12421/65536), (36621/65536), (-4689435371/10000000000), ⟨(27/64), (15/32)⟩⟩, 0, 22, 20⟩
private theorem valid13 : OrdinaryEvidence p13 Degree22Ordinary.domain := extract 13 p13 rfl

private def p14 : TraceProfile := ⟨⟨11, 7, (15851/65536), (13243/65536), (17829/32768), (-4413809845/10000000000), ⟨(15/32), (33/64)⟩⟩, 0, 22, 20⟩
private theorem valid14 : OrdinaryEvidence p14 Degree22Ordinary.domain := extract 14 p14 rfl

private def p15 : TraceProfile := ⟨⟨11, 7, (16857/65536), (13733/65536), (34993/65536), (-4220694366/10000000000), ⟨(1/2), (35/64)⟩⟩, 0, 22, 20⟩
private theorem valid15 : OrdinaryEvidence p15 Degree22Ordinary.domain := extract 15 p15 rfl

private def p16 : TraceProfile := ⟨⟨11, 7, (10819/65536), (5045/32768), (38651/65536), (-5259135942/10000000000), ⟨(5/16), (23/64)⟩⟩, 0, 22, 20⟩
private theorem valid16 : OrdinaryEvidence p16 Degree22Ordinary.domain := extract 16 p16 rfl

private def p17 : TraceProfile := ⟨⟨11, 7, (11825/65536), (10815/65536), (9527/16384), (-5107718392/10000000000), ⟨(11/32), (25/64)⟩⟩, 0, 22, 20⟩
private theorem valid17 : OrdinaryEvidence p17 Degree22Ordinary.domain := extract 17 p17 rfl

private def p19 : TraceProfile := ⟨⟨11, 7, (2145/16384), (16805/65536), (36621/65536), (-4542878784/10000000000), ⟨(27/64), (15/32)⟩⟩, 0, 22, 20⟩
private theorem valid19 : OrdinaryEvidence p19 Degree22Ordinary.domain := extract 19 p19 rfl

private def p20 : TraceProfile := ⟨⟨11, 7, (9483/65536), (4479/16384), (17829/32768), (-4246956208/10000000000), ⟨(15/32), (33/64)⟩⟩, 0, 22, 20⟩
private theorem valid20 : OrdinaryEvidence p20 Degree22Ordinary.domain := extract 20 p20 rfl

private def p21 : TraceProfile := ⟨⟨11, 7, (10085/65536), (18579/65536), (34993/65536), (-4042748467/10000000000), ⟨(1/2), (35/64)⟩⟩, 0, 22, 20⟩
private theorem valid21 : OrdinaryEvidence p21 Degree22Ordinary.domain := extract 21 p21 rfl

private def p22 : TraceProfile := ⟨⟨11, 7, (19121/65536), (917/4096), (16725/32768), (-3857766642/10000000000), ⟨(37/64), (39/64)⟩⟩, 0, 22, 20⟩
private theorem valid22 : OrdinaryEvidence p22 Degree22Ordinary.domain := extract 22 p22 rfl

private def p23 : TraceProfile := ⟨⟨11, 7, (19625/65536), (3713/16384), (33101/65536), (-3751636177/10000000000), ⟨(19/32), (5/8)⟩⟩, 0, 22, 20⟩
private theorem valid23 : OrdinaryEvidence p23 Degree22Ordinary.domain := extract 23 p23 rfl

private def p24 : TraceProfile := ⟨⟨11, 7, (715/4096), (19851/65536), (16725/32768), (-3638125018/10000000000), ⟨(37/64), (39/64)⟩⟩, 0, 22, 20⟩
private theorem valid24 : OrdinaryEvidence p24 Degree22Ordinary.domain := extract 24 p24 rfl

private def p25 : TraceProfile := ⟨⟨11, 7, (11741/65536), (10047/32768), (33101/65536), (-3529662693/10000000000), ⟨(19/32), (5/8)⟩⟩, 0, 22, 20⟩
private theorem valid25 : OrdinaryEvidence p25 Degree22Ordinary.domain := extract 25 p25 rfl

private def p29 : TraceProfile := ⟨⟨11, 7, (16605/65536), (6807/32768), (35161/65536), (-4365311047/10000000000), ⟨(1/2), (17/32)⟩⟩, 0, 22, 20⟩
private theorem valid29 : OrdinaryEvidence p29 Degree22Ordinary.domain := extract 29 p29 rfl

private def p30 : TraceProfile := ⟨⟨11, 7, (17109/65536), (1731/8192), (34825/65536), (-4266875918/10000000000), ⟨(33/64), (35/64)⟩⟩, 0, 22, 20⟩
private theorem valid30 : OrdinaryEvidence p30 Degree22Ordinary.domain := extract 30 p30 rfl

private def p31 : TraceProfile := ⟨⟨11, 7, (18115/65536), (7141/32768), (34143/65536), (-4065620797/10000000000), ⟨(35/64), (37/64)⟩⟩, 0, 22, 20⟩
private theorem valid31 : OrdinaryEvidence p31 Degree22Ordinary.domain := extract 31 p31 rfl

private def p32 : TraceProfile := ⟨⟨11, 7, (9309/32768), (7241/32768), (33797/65536), (-3962285085/10000000000), ⟨(9/16), (19/32)⟩⟩, 0, 22, 20⟩
private theorem valid32 : OrdinaryEvidence p32 Degree22Ordinary.domain := extract 32 p32 rfl

private def p35 : TraceProfile := ⟨⟨11, 7, (15599/65536), (13113/65536), (17911/32768), (-4556774293/10000000000), ⟨(15/32), (1/2)⟩⟩, 0, 22, 20⟩
private theorem valid35 : OrdinaryEvidence p35 Degree22Ordinary.domain := extract 35 p35 rfl

private def p36 : TraceProfile := ⟨⟨11, 7, (8051/32768), (13369/65536), (35493/65536), (-4461801489/10000000000), ⟨(31/64), (33/64)⟩⟩, 0, 22, 20⟩
private theorem valid36 : OrdinaryEvidence p36 Degree22Ordinary.domain := extract 36 p36 rfl

private def p42 : TraceProfile := ⟨⟨11, 7, (5419/32768), (9661/32768), (34143/65536), (-3853322033/10000000000), ⟨(35/64), (37/64)⟩⟩, 0, 22, 20⟩
private theorem valid42 : OrdinaryEvidence p42 Degree22Ordinary.domain := extract 42 p42 rfl

private def p43 : TraceProfile := ⟨⟨11, 7, (11139/65536), (9797/32768), (33797/65536), (-3746187423/10000000000), ⟨(9/16), (19/32)⟩⟩, 0, 22, 20⟩
private theorem valid43 : OrdinaryEvidence p43 Degree22Ordinary.domain := extract 43 p43 rfl

private def p45 : TraceProfile := ⟨⟨11, 7, (22149/65536), (16325/65536), (28697/65536), (-2212883065/10000000000), ⟨(25/32), (53/64)⟩⟩, 0, 22, 20⟩
private theorem valid45 : OrdinaryEvidence p45 Degree22Ordinary.domain := extract 45 p45 rfl

private def p46 : TraceProfile := ⟨⟨11, 7, (23009/65536), (16447/65536), (14003/32768), (-2003049835/10000000000), ⟨(13/16), (55/64)⟩⟩, 0, 22, 20⟩
private theorem valid46 : OrdinaryEvidence p46 Degree22Ordinary.domain := extract 46 p46 rfl

private def p47 : TraceProfile := ⟨⟨11, 7, (8505/32768), (22435/65536), (3373/8192), (-1513992895/10000000000), ⟨(55/64), (29/32)⟩⟩, 0, 22, 20⟩
private theorem valid47 : OrdinaryEvidence p47 Degree22Ordinary.domain := extract 47 p47 rfl

private def p48 : TraceProfile := ⟨⟨11, 7, (4403/16384), (22519/65536), (26315/65536), (-1293375195/10000000000), ⟨(57/64), (15/16)⟩⟩, 0, 22, 20⟩
private theorem valid48 : OrdinaryEvidence p48 Degree22Ordinary.domain := extract 48 p48 rfl

private def p49 : TraceProfile := ⟨⟨11, 7, (19999/65536), (21503/65536), (35629/65536), (-3640436952/10000000000), ⟨(45/64), (3/4)⟩⟩, 0, 22, 20⟩
private theorem valid49 : OrdinaryEvidence p49 Degree22Ordinary.domain := extract 49 p49 rfl

private def p50 : TraceProfile := ⟨⟨11, 7, (20859/65536), (16089/65536), (29747/65536), (-2527970715/10000000000), ⟨(47/64), (25/32)⟩⟩, 0, 22, 20⟩
private theorem valid50 : OrdinaryEvidence p50 Degree22Ordinary.domain := extract 50 p50 rfl

private def p51 : TraceProfile := ⟨⟨11, 7, (2231/8192), (20643/65536), (37699/65536), (-4197984312/10000000000), ⟨(5/8), (43/64)⟩⟩, 0, 22, 20⟩
private theorem valid51 : OrdinaryEvidence p51 Degree22Ordinary.domain := extract 51 p51 rfl

private def p52 : TraceProfile := ⟨⟨11, 7, (4677/16384), (21023/65536), (36871/65536), (-3979527669/10000000000), ⟨(21/32), (45/64)⟩⟩, 0, 22, 20⟩
private theorem valid52 : OrdinaryEvidence p52 Degree22Ordinary.domain := extract 52 p52 rfl

private def p53 : TraceProfile := ⟨⟨11, 7, (18515/65536), (353/1024), (25331/65536), (-965379091/10000000000), ⟨(15/16), (63/64)⟩⟩, 0, 22, 20⟩
private theorem valid53 : OrdinaryEvidence p53 Degree22Ordinary.domain := extract 53 p53 rfl

private def p54 : TraceProfile := ⟨⟨11, 7, (19117/65536), (22609/65536), (12345/32768), (-748504625/10000000000), ⟨(31/32), (65/64)⟩⟩, 0, 22, 20⟩
private theorem valid54 : OrdinaryEvidence p54 Degree22Ordinary.domain := extract 54 p54 rfl

private def p55 : TraceProfile := ⟨⟨11, 7, (14601/65536), (2721/8192), (29747/65536), (-2405990428/10000000000), ⟨(47/64), (25/32)⟩⟩, 0, 22, 20⟩
private theorem valid55 : OrdinaryEvidence p55 Degree22Ordinary.domain := extract 55 p55 rfl

private def p56 : TraceProfile := ⟨⟨11, 7, (969/4096), (11043/32768), (28697/65536), (-2070217676/10000000000), ⟨(25/32), (53/64)⟩⟩, 0, 22, 20⟩
private theorem valid56 : OrdinaryEvidence p56 Degree22Ordinary.domain := extract 56 p56 rfl

private def p57 : TraceProfile := ⟨⟨11, 7, (8053/32768), (5563/16384), (14003/32768), (-1847294854/10000000000), ⟨(13/16), (55/64)⟩⟩, 0, 22, 20⟩
private theorem valid57 : OrdinaryEvidence p57 Degree22Ordinary.domain := extract 57 p57 rfl

private def p58 : TraceProfile := ⟨⟨11, 7, (6247/32768), (20643/65536), (32221/65536), (-3184983654/10000000000), ⟨(5/8), (43/64)⟩⟩, 0, 22, 20⟩
private theorem valid58 : OrdinaryEvidence p58 Degree22Ordinary.domain := extract 58 p58 rfl

private def p59 : TraceProfile := ⟨⟨11, 7, (1637/8192), (21023/65536), (15757/32768), (-2963465805/10000000000), ⟨(21/32), (45/64)⟩⟩, 0, 22, 20⟩
private theorem valid59 : OrdinaryEvidence p59 Degree22Ordinary.domain := extract 59 p59 rfl

private def p60 : TraceProfile := ⟨⟨11, 7, (13999/65536), (21503/65536), (7613/16384), (-2629353471/10000000000), ⟨(45/64), (3/4)⟩⟩, 0, 22, 20⟩
private theorem valid60 : OrdinaryEvidence p60 Degree22Ordinary.domain := extract 60 p60 rfl

private def p61 : TraceProfile := ⟨⟨11, 7, (16859/65536), (11205/32768), (27153/65536), (-1632874210/10000000000), ⟨(55/64), (57/64)⟩⟩, 0, 22, 20⟩
private theorem valid61 : OrdinaryEvidence p61 Degree22Ordinary.domain := extract 61 p61 rfl

private def p62 : TraceProfile := ⟨⟨11, 7, (2145/8192), (22459/65536), (26815/65536), (-1521512100/10000000000), ⟨(7/8), (29/32)⟩⟩, 0, 22, 20⟩
private theorem valid62 : OrdinaryEvidence p62 Degree22Ordinary.domain := extract 62 p62 rfl

private def p63 : TraceProfile := ⟨⟨11, 7, (17461/65536), (22501/65536), (26481/65536), (-1410635952/10000000000), ⟨(57/64), (59/64)⟩⟩, 0, 22, 20⟩
private theorem valid63 : OrdinaryEvidence p63 Degree22Ordinary.domain := extract 63 p63 rfl

private def p65 : TraceProfile := ⟨⟨11, 7, (8881/32768), (22535/65536), (26149/65536), (-1300070925/10000000000), ⟨(29/32), (15/16)⟩⟩, 0, 22, 20⟩
private theorem valid65 : OrdinaryEvidence p65 Degree22Ordinary.domain := extract 65 p65 rfl

private def p69 : TraceProfile := ⟨⟨11, 7, (3989/16384), (11107/32768), (14089/32768), (-1967585727/10000000000), ⟨(13/16), (27/32)⟩⟩, 0, 22, 20⟩
private theorem valid69 : OrdinaryEvidence p69 Degree22Ordinary.domain := extract 69 p69 rfl

private def p70 : TraceProfile := ⟨⟨11, 7, (16257/65536), (22287/65536), (13917/32768), (-1855632145/10000000000), ⟨(53/64), (55/64)⟩⟩, 0, 22, 20⟩
private theorem valid70 : OrdinaryEvidence p70 Degree22Ordinary.domain := extract 70 p70 rfl

private def p71 : TraceProfile := ⟨⟨11, 7, (7677/32768), (22039/65536), (28871/65536), (-2192079632/10000000000), ⟨(25/32), (13/16)⟩⟩, 0, 22, 20⟩
private theorem valid71 : OrdinaryEvidence p71 Degree22Ordinary.domain := extract 71 p71 rfl

private def p72 : TraceProfile := ⟨⟨11, 7, (15655/65536), (22131/65536), (7131/16384), (-2079721118/10000000000), ⟨(51/64), (53/64)⟩⟩, 0, 22, 20⟩
private theorem valid72 : OrdinaryEvidence p72 Degree22Ordinary.domain := extract 72 p72 rfl

private def p84 : TraceProfile := ⟨⟨11, 7, (9935/32768), (22599/65536), (23907/65536), (-538953558/10000000000), ⟨(65/64), (67/64)⟩⟩, 0, 22, 20⟩
private theorem valid84 : OrdinaryEvidence p84 Degree22Ordinary.domain := extract 84 p84 rfl

private def p86 : TraceProfile := ⟨⟨11, 7, (20171/65536), (11293/32768), (1475/4096), (-432139639/10000000000), ⟨(33/32), (17/16)⟩⟩, 0, 22, 20⟩
private theorem valid86 : OrdinaryEvidence p86 Degree22Ordinary.domain := extract 86 p86 rfl

private def p88 : TraceProfile := ⟨⟨11, 7, (2559/8192), (2821/8192), (91/256), (-325846864/10000000000), ⟨(67/64), (69/64)⟩⟩, 0, 22, 20⟩
private theorem valid88 : OrdinaryEvidence p88 Degree22Ordinary.domain := extract 88 p88 rfl

private def p90 : TraceProfile := ⟨⟨11, 7, (20773/65536), (11273/32768), (22995/65536), (-220144578/10000000000), ⟨(17/16), (35/32)⟩⟩, 0, 22, 20⟩
private theorem valid90 : OrdinaryEvidence p90 Degree22Ordinary.domain := extract 90 p90 rfl

private def p93 : TraceProfile := ⟨⟨11, 7, (11741/32768), (22175/65536), (10223/32768), (814896301/10000000000), ⟨(77/64), (79/64)⟩⟩, 0, 22, 20⟩
private theorem valid93 : OrdinaryEvidence p93 Degree22Ordinary.domain := extract 93 p93 rfl

private def p95 : TraceProfile := ⟨⟨11, 7, (23783/65536), (11059/32768), (20181/65536), (931564753/10000000000), ⟨(39/32), (5/4)⟩⟩, 0, 22, 20⟩
private theorem valid95 : OrdinaryEvidence p95 Degree22Ordinary.domain := extract 95 p95 rfl

private def p97 : TraceProfile := ⟨⟨11, 7, (715/2048), (2785/8192), (5247/16384), (579951769/10000000000), ⟨(75/64), (77/64)⟩⟩, 0, 22, 20⟩
private theorem valid97 : OrdinaryEvidence p97 Degree22Ordinary.domain := extract 97 p97 rfl

private def p99 : TraceProfile := ⟨⟨11, 7, (23181/65536), (22229/65536), (20715/65536), (697707953/10000000000), ⟨(19/16), (39/32)⟩⟩, 0, 22, 20⟩
private theorem valid99 : OrdinaryEvidence p99 Degree22Ordinary.domain := extract 99 p99 rfl

private def p101 : TraceProfile := ⟨⟨11, 7, (21977/65536), (1401/4096), (21827/65536), (227329452/10000000000), ⟨(9/8), (37/32)⟩⟩, 0, 22, 20⟩
private theorem valid101 : OrdinaryEvidence p101 Degree22Ordinary.domain := extract 101 p101 rfl

private def p103 : TraceProfile := ⟨⟨11, 7, (11139/32768), (11187/32768), (21543/65536), (345450928/10000000000), ⟨(73/64), (75/64)⟩⟩, 0, 22, 20⟩
private theorem valid103 : OrdinaryEvidence p103 Degree22Ordinary.domain := extract 103 p103 rfl

private def p107 : TraceProfile := ⟨⟨11, 7, (21375/65536), (22489/65536), (5601/16384), (-8346178/10000000000), ⟨(35/32), (9/8)⟩⟩, 0, 22, 20⟩
private theorem valid107 : OrdinaryEvidence p107 Degree22Ordinary.domain := extract 107 p107 rfl

private def p109 : TraceProfile := ⟨⟨11, 7, (5419/16384), (11227/32768), (11057/32768), (109271153/10000000000), ⟨(71/64), (73/64)⟩⟩, 0, 22, 20⟩
private theorem valid109 : OrdinaryEvidence p109 Degree22Ordinary.domain := extract 109 p109 rfl

private def p118 : TraceProfile := ⟨⟨41, 25, (6407/16384), (20387/65536), (18069/65536), (894439099/10000000000), ⟨(157/128), (159/128)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid118 : OrdinaryEvidence p118 Degree22Ordinary.domain := extract 118 p118 rfl

private def p120 : TraceProfile := ⟨⟨11, 7, (11967/32768), (2761/8192), (20049/65536), (897613374/10000000000), ⟨(79/64), (5/4)⟩⟩, 0, 22, 20⟩
private theorem valid120 : OrdinaryEvidence p120 Degree22Ordinary.domain := extract 120 p120 rfl

private def p122 : TraceProfile := ⟨⟨11, 7, (4591/16384), (2823/8192), (25493/65536), (-1080355783/10000000000), ⟨(15/16), (31/32)⟩⟩, 0, 22, 20⟩
private theorem valid122 : OrdinaryEvidence p122 Degree22Ordinary.domain := extract 122 p122 rfl

private def p124 : TraceProfile := ⟨⟨11, 7, (18665/65536), (22599/65536), (12585/32768), (-971236200/10000000000), ⟨(61/64), (63/64)⟩⟩, 0, 22, 20⟩
private theorem valid124 : OrdinaryEvidence p124 Degree22Ordinary.domain := extract 124 p124 rfl

private def p126 : TraceProfile := ⟨⟨11, 7, (18967/65536), (22607/65536), (24849/65536), (-862550957/10000000000), ⟨(31/32), 1⟩⟩, 0, 22, 20⟩
private theorem valid126 : OrdinaryEvidence p126 Degree22Ordinary.domain := extract 126 p126 rfl

private def p128 : TraceProfile := ⟨⟨11, 7, (4817/16384), (11305/32768), (6133/16384), (-754312692/10000000000), ⟨(63/64), (65/64)⟩⟩, 0, 22, 20⟩
private theorem valid128 : OrdinaryEvidence p128 Degree22Ordinary.domain := extract 128 p128 rfl

private def p138 : TraceProfile := ⟨⟨11, 7, (19719/65536), (5651/16384), (12031/32768), (-651444552/10000000000), ⟨(65/64), (33/32)⟩⟩, 0, 22, 20⟩
private theorem valid138 : OrdinaryEvidence p138 Degree22Ordinary.domain := extract 138 p138 rfl

private def p142 : TraceProfile := ⟨⟨11, 7, (5005/16384), (22593/65536), (23753/65536), (-543976007/10000000000), ⟨(33/32), (67/64)⟩⟩, 0, 22, 20⟩
private theorem valid142 : OrdinaryEvidence p142 Degree22Ordinary.domain := extract 142 p142 rfl

private def p151 : TraceProfile := ⟨⟨11, 7, (1383/4096), (22395/65536), (21685/65536), (193129544/10000000000), ⟨(73/64), (37/32)⟩⟩, 0, 22, 20⟩
private theorem valid151 : OrdinaryEvidence p151 Degree22Ordinary.domain := extract 151 p151 rfl

private def p156 : TraceProfile := ⟨⟨11, 7, (22429/65536), (1397/4096), (21403/65536), (308982293/10000000000), ⟨(37/32), (75/64)⟩⟩, 0, 22, 20⟩
private theorem valid156 : OrdinaryEvidence p156 Degree22Ordinary.domain := extract 156 p156 rfl

private def p158 : TraceProfile := ⟨⟨11, 7, (11365/32768), (22305/65536), (21125/65536), (427058268/10000000000), ⟨(75/64), (19/16)⟩⟩, 0, 22, 20⟩
private theorem valid158 : OrdinaryEvidence p158 Degree22Ordinary.domain := extract 158 p158 rfl

private def p160 : TraceProfile := ⟨⟨11, 7, (23031/65536), (22255/65536), (20851/65536), (544789583/10000000000), ⟨(19/16), (77/64)⟩⟩, 0, 22, 20⟩
private theorem valid160 : OrdinaryEvidence p160 Degree22Ordinary.domain := extract 160 p160 rfl

private def p162 : TraceProfile := ⟨⟨11, 7, (23633/65536), (22147/65536), (20313/65536), (780334685/10000000000), ⟨(39/32), (79/64)⟩⟩, 0, 22, 20⟩
private theorem valid162 : OrdinaryEvidence p162 Degree22Ordinary.domain := extract 162 p162 rfl

private def p165 : TraceProfile := ⟨⟨41, 25, (25303/65536), (20439/65536), (9149/32768), (794687493/10000000000), ⟨(155/128), (157/128)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid165 : OrdinaryEvidence p165 Degree22Ordinary.domain := extract 165 p165 rfl

private def p168 : TraceProfile := ⟨⟨41, 25, (24979/65536), (20489/65536), (9265/32768), (713188807/10000000000), ⟨(153/128), (155/128)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid168 : OrdinaryEvidence p168 Degree22Ordinary.domain := extract 168 p168 rfl

private def p171 : TraceProfile := ⟨⟨41, 25, (24655/65536), (2567/8192), (18765/65536), (646246688/10000000000), ⟨(151/128), (153/128)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid171 : OrdinaryEvidence p171 Degree22Ordinary.domain := extract 171 p171 rfl

private def p181 : TraceProfile := ⟨⟨11, 7, (2653/8192), (22505/65536), (11275/32768), (-119212305/10000000000), ⟨(35/32), (71/64)⟩⟩, 0, 22, 20⟩
private theorem valid181 : OrdinaryEvidence p181 Degree22Ordinary.domain := extract 181 p181 rfl

private def p184 : TraceProfile := ⟨⟨11, 7, (10763/32768), (2809/8192), (11129/32768), (-14541713/10000000000), ⟨(71/64), (9/8)⟩⟩, 0, 22, 20⟩
private theorem valid184 : OrdinaryEvidence p184 Degree22Ordinary.domain := extract 184 p184 rfl

private def p189 : TraceProfile := ⟨⟨11, 7, (14451/65536), (10853/32768), (29923/65536), (-2528935428/10000000000), ⟨(47/64), (49/64)⟩⟩, 0, 22, 20⟩
private theorem valid189 : OrdinaryEvidence p189 Degree22Ordinary.domain := extract 189 p189 rfl

private def p190 : TraceProfile := ⟨⟨11, 7, (461/2048), (21827/65536), (29571/65536), (-2416557066/10000000000), ⟨(3/4), (25/32)⟩⟩, 0, 22, 20⟩
private theorem valid190 : OrdinaryEvidence p190 Degree22Ordinary.domain := extract 190 p190 rfl

private def p193 : TraceProfile := ⟨⟨11, 7, (2473/8192), (21431/65536), (8959/16384), (-3779416838/10000000000), ⟨(45/64), (47/64)⟩⟩, 0, 22, 20⟩
private theorem valid193 : OrdinaryEvidence p193 Degree22Ordinary.domain := extract 193 p193 rfl

private def p194 : TraceProfile := ⟨⟨11, 7, (10107/32768), (10787/32768), (17711/32768), (-3646670573/10000000000), ⟨(23/32), (3/4)⟩⟩, 0, 22, 20⟩
private theorem valid194 : OrdinaryEvidence p194 Degree22Ordinary.domain := extract 194 p194 rfl

private def p197 : TraceProfile := ⟨⟨11, 7, (12945/65536), (20933/65536), (31691/65536), (-3088585634/10000000000), ⟨(21/32), (11/16)⟩⟩, 0, 22, 20⟩
private theorem valid197 : OrdinaryEvidence p197 Degree22Ordinary.domain := extract 197 p197 rfl

private def p198 : TraceProfile := ⟨⟨11, 7, (6623/32768), (21111/65536), (31337/65536), (-2976963963/10000000000), ⟨(43/64), (45/64)⟩⟩, 0, 22, 20⟩
private theorem valid198 : OrdinaryEvidence p198 Degree22Ordinary.domain := extract 198 p198 rfl

private def p200 : TraceProfile := ⟨⟨11, 7, (7075/32768), (10787/32768), (30275/65536), (-2641319980/10000000000), ⟨(23/32), (3/4)⟩⟩, 0, 22, 20⟩
private theorem valid200 : OrdinaryEvidence p200 Degree22Ordinary.domain := extract 200 p200 rfl

private def p201 : TraceProfile := ⟨⟨11, 7, (13849/65536), (21431/65536), (30629/65536), (-2753626068/10000000000), ⟨(45/64), (47/64)⟩⟩, 0, 22, 20⟩
private theorem valid201 : OrdinaryEvidence p201 Degree22Ordinary.domain := extract 201 p201 rfl

private def p202 : TraceProfile := ⟨⟨11, 7, (12343/65536), (5135/16384), (16199/32768), (-3309998182/10000000000), ⟨(5/8), (21/32)⟩⟩, 0, 22, 20⟩
private theorem valid202 : OrdinaryEvidence p202 Degree22Ordinary.domain := extract 202 p202 rfl

private def p203 : TraceProfile := ⟨⟨11, 7, (18063/65536), (10371/32768), (9373/16384), (-4219385339/10000000000), ⟨(41/64), (43/64)⟩⟩, 0, 22, 20⟩
private theorem valid203 : OrdinaryEvidence p203 Degree22Ordinary.domain := extract 203 p203 rfl

private def p204 : TraceProfile := ⟨⟨11, 7, (18493/65536), (20933/65536), (18539/32768), (-4110041766/10000000000), ⟨(21/32), (11/16)⟩⟩, 0, 22, 20⟩
private theorem valid204 : OrdinaryEvidence p204 Degree22Ordinary.domain := extract 204 p204 rfl

private def p205 : TraceProfile := ⟨⟨11, 7, (4731/16384), (21111/65536), (4583/8192), (-4000036955/10000000000), ⟨(43/64), (45/64)⟩⟩, 0, 22, 20⟩
private theorem valid205 : OrdinaryEvidence p205 Degree22Ordinary.domain := extract 205 p205 rfl

private def p207 : TraceProfile := ⟨⟨11, 7, (3161/16384), (10371/32768), (8011/16384), (-3199439428/10000000000), ⟨(41/64), (43/64)⟩⟩, 0, 22, 20⟩
private theorem valid207 : OrdinaryEvidence p207 Degree22Ordinary.domain := extract 207 p207 rfl

private def p240 : TraceProfile := ⟨⟨11, 7, (9107/32768), (11287/32768), (3207/8192), (-1196366771/10000000000), ⟨(15/16), (61/64)⟩⟩, 0, 22, 20⟩
private theorem valid240 : OrdinaryEvidence p240 Degree22Ordinary.domain := extract 240 p240 rfl

private def p250 : TraceProfile := ⟨⟨41, 25, (24655/65536), (2567/8192), (18765/65536), (673021146/10000000000), ⟨(151/128), (153/128)⟩⟩, (3873/65536), (2222/100), 20⟩
private theorem valid250 : OrdinaryEvidence p250 Degree22Ordinary.domain := extract 250 p250 rfl

private def p252 : TraceProfile := ⟨⟨41, 25, (12895/32768), (2545/8192), (4489/16384), (944100993/10000000000), ⟨(79/64), (5/4)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid252 : OrdinaryEvidence p252 Degree22Ordinary.domain := extract 252 p252 rfl

private def p255 : TraceProfile := ⟨⟨41, 25, (12733/32768), (20413/65536), (18183/65536), (844640997/10000000000), ⟨(39/32), (79/64)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid255 : OrdinaryEvidence p255 Degree22Ordinary.domain := extract 255 p255 rfl

private def p259 : TraceProfile := ⟨⟨11, 7, (10311/32768), (11279/32768), (23145/65536), (-330487443/10000000000), ⟨(17/16), (69/64)⟩⟩, 0, 22, 20⟩
private theorem valid259 : OrdinaryEvidence p259 Degree22Ordinary.domain := extract 259 p259 rfl

private def p261 : TraceProfile := ⟨⟨41, 25, (12003/32768), (20623/65536), (19243/65536), (471547549/10000000000), ⟨(147/128), (149/128)⟩⟩, (3873/65536), (2222/100), 20⟩
private theorem valid261 : OrdinaryEvidence p261 Degree22Ordinary.domain := extract 261 p261 rfl

private def p263 : TraceProfile := ⟨⟨41, 25, (23681/65536), (20661/65536), (9743/32768), (370085306/10000000000), ⟨(145/128), (147/128)⟩⟩, (3873/65536), (2222/100), 20⟩
private theorem valid263 : OrdinaryEvidence p263 Degree22Ordinary.domain := extract 263 p263 rfl

private def p274 : TraceProfile := ⟨⟨11, 7, (28767/65536), (20829/65536), (18829/65536), (2374267750/10000000000), ⟨(95/64), (49/32)⟩⟩, 0, 22, 20⟩
private theorem valid274 : OrdinaryEvidence p274 Degree22Ordinary.domain := extract 274 p274 rfl

private def p275 : TraceProfile := ⟨⟨11, 7, (28767/65536), (5165/16384), (18357/65536), (2597132738/10000000000), ⟨(97/64), (25/16)⟩⟩, 0, 22, 20⟩
private theorem valid275 : OrdinaryEvidence p275 Degree22Ordinary.domain := extract 275 p275 rfl

private def p276 : TraceProfile := ⟨⟨11, 7, (3067/8192), (21965/65536), (4883/16384), (1315393073/10000000000), ⟨(5/4), (83/64)⟩⟩, 0, 22, 20⟩
private theorem valid276 : OrdinaryEvidence p276 Degree22Ordinary.domain := extract 276 p276 rfl

private def p277 : TraceProfile := ⟨⟨11, 7, (12569/32768), (21833/65536), (9515/32768), (1546353722/10000000000), ⟨(41/32), (85/64)⟩⟩, 0, 22, 20⟩
private theorem valid277 : OrdinaryEvidence p277 Degree22Ordinary.domain := extract 277 p277 rfl

private def p278 : TraceProfile := ⟨⟨11, 7, (26041/65536), (15981/65536), (15191/65536), (2365023577/10000000000), ⟨(85/64), (11/8)⟩⟩, 0, 22, 20⟩
private theorem valid278 : OrdinaryEvidence p278 Degree22Ordinary.domain := extract 278 p278 rfl

private def p279 : TraceProfile := ⟨⟨11, 7, (26643/65536), (15871/65536), (7401/32768), (2546034747/10000000000), ⟨(87/64), (45/32)⟩⟩, 0, 22, 20⟩
private theorem valid279 : OrdinaryEvidence p279 Degree22Ordinary.domain := extract 279 p279 rfl

private def p280 : TraceProfile := ⟨⟨11, 7, (27547/65536), (7849/32768), (445/2048), (2813744766/10000000000), ⟨(45/32), (93/64)⟩⟩, 0, 22, 20⟩
private theorem valid280 : OrdinaryEvidence p280 Degree22Ordinary.domain := extract 280 p280 rfl

private def p281 : TraceProfile := ⟨⟨11, 7, (28149/65536), (21077/65536), (4891/16384), (2080940401/10000000000), ⟨(23/16), (95/64)⟩⟩, 0, 22, 20⟩
private theorem valid281 : OrdinaryEvidence p281 Degree22Ordinary.domain := extract 281 p281 rfl

private def p282 : TraceProfile := ⟨⟨11, 7, (28767/65536), (10201/32768), (17675/65536), (2924194765/10000000000), ⟨(25/16), (103/64)⟩⟩, 0, 22, 20⟩
private theorem valid282 : OrdinaryEvidence p282 Degree22Ordinary.domain := extract 282 p282 rfl

private def p283 : TraceProfile := ⟨⟨11, 7, (28767/65536), (5057/16384), (8619/32768), (3137498123/10000000000), ⟨(51/32), (105/64)⟩⟩, 0, 22, 20⟩
private theorem valid283 : OrdinaryEvidence p283 Degree22Ordinary.domain := extract 283 p283 rfl

private def p284 : TraceProfile := ⟨⟨11, 7, (28767/65536), (19965/65536), (8303/32768), (3450685714/10000000000), ⟨(105/64), (27/16)⟩⟩, 0, 22, 20⟩
private theorem valid284 : OrdinaryEvidence p284 Degree22Ordinary.domain := extract 284 p284 rfl

private def p285 : TraceProfile := ⟨⟨11, 7, (28767/65536), (4947/16384), (16201/65536), (3655109668/10000000000), ⟨(107/64), (55/32)⟩⟩, 0, 22, 20⟩
private theorem valid285 : OrdinaryEvidence p285 Degree22Ordinary.domain := extract 285 p285 rfl

private def p286 : TraceProfile := ⟨⟨11, 7, (28767/65536), (19523/65536), (61/256), (3955315964/10000000000), ⟨(55/32), (113/64)⟩⟩, 0, 22, 20⟩
private theorem valid286 : OrdinaryEvidence p286 Degree22Ordinary.domain := extract 286 p286 rfl

private def p287 : TraceProfile := ⟨⟨11, 7, (28767/65536), (19347/65536), (15241/65536), (4151276859/10000000000), ⟨(7/4), (115/64)⟩⟩, 0, 22, 20⟩
private theorem valid287 : OrdinaryEvidence p287 Degree22Ordinary.domain := extract 287 p287 rfl

private def p288 : TraceProfile := ⟨⟨11, 7, (28767/65536), (19083/65536), (14699/65536), (4439328642/10000000000), ⟨(115/64), (59/32)⟩⟩, 0, 22, 20⟩
private theorem valid288 : OrdinaryEvidence p288 Degree22Ordinary.domain := extract 288 p288 rfl

private def p289 : TraceProfile := ⟨⟨11, 7, (28767/65536), (18907/65536), (12267/65536), (4920329659/10000000000), ⟨(117/64), (15/8)⟩⟩, 0, 22, 20⟩
private theorem valid289 : OrdinaryEvidence p289 Degree22Ordinary.domain := extract 289 p289 rfl

private def p290 : TraceProfile := ⟨⟨11, 7, (20461/65536), (21621/65536), (9151/32768), (2032760284/10000000000), ⟨(85/64), (11/8)⟩⟩, 0, 22, 20⟩
private theorem valid290 : OrdinaryEvidence p290 Degree22Ordinary.domain := extract 290 p290 rfl

private def p291 : TraceProfile := ⟨⟨11, 7, (10467/32768), (671/2048), (8917/32768), (2222847648/10000000000), ⟨(87/64), (45/32)⟩⟩, 0, 22, 20⟩
private theorem valid291 : OrdinaryEvidence p291 Degree22Ordinary.domain := extract 291 p291 rfl

private def p292 : TraceProfile := ⟨⟨11, 7, (25891/65536), (10829/32768), (18421/65536), (1745902731/10000000000), ⟨(85/64), (87/64)⟩⟩, 0, 22, 20⟩
private theorem valid292 : OrdinaryEvidence p292 Degree22Ordinary.domain := extract 292 p292 rfl

private def p295 : TraceProfile := ⟨⟨11, 7, (1637/4096), (7977/32768), (3773/16384), (2367196816/10000000000), ⟨(43/32), (11/8)⟩⟩, 0, 22, 20⟩
private theorem valid295 : OrdinaryEvidence p295 Degree22Ordinary.domain := extract 295 p295 rfl

private def p298 : TraceProfile := ⟨⟨11, 7, (26493/65536), (15899/65536), (7449/32768), (2458107266/10000000000), ⟨(87/64), (89/64)⟩⟩, 0, 22, 20⟩
private theorem valid298 : OrdinaryEvidence p298 Degree22Ordinary.domain := extract 298 p298 rfl

private def p301 : TraceProfile := ⟨⟨11, 7, (5263/16384), (10717/32768), (17719/65536), (2222040653/10000000000), ⟨(11/8), (45/32)⟩⟩, 0, 22, 20⟩
private theorem valid301 : OrdinaryEvidence p301 Degree22Ordinary.domain := extract 301 p301 rfl

private def p304 : TraceProfile := ⟨⟨11, 7, (20579/65536), (21585/65536), (2273/8192), (2031773944/10000000000), ⟨(43/32), (11/8)⟩⟩, 0, 22, 20⟩
private theorem valid304 : OrdinaryEvidence p304 Degree22Ordinary.domain := extract 304 p304 rfl

private def p307 : TraceProfile := ⟨⟨11, 7, (1301/4096), (10755/32768), (8975/32768), (2127202922/10000000000), ⟨(87/64), (89/64)⟩⟩, 0, 22, 20⟩
private theorem valid307 : OrdinaryEvidence p307 Degree22Ordinary.domain := extract 307 p307 rfl

private def p309 : TraceProfile := ⟨⟨11, 7, (6247/16384), (21867/65536), (9577/32768), (1398360946/10000000000), ⟨(41/32), (21/16)⟩⟩, 0, 22, 20⟩
private theorem valid309 : OrdinaryEvidence p309 Degree22Ordinary.domain := extract 309 p309 rfl

private def p312 : TraceProfile := ⟨⟨11, 7, (25289/65536), (21799/65536), (9453/32768), (1514483598/10000000000), ⟨(83/64), (85/64)⟩⟩, 0, 22, 20⟩
private theorem valid312 : OrdinaryEvidence p312 Degree22Ordinary.domain := extract 312 p312 rfl

private def p315 : TraceProfile := ⟨⟨11, 7, (19751/65536), (21833/65536), (9515/32768), (1742624318/10000000000), ⟨(41/32), (85/64)⟩⟩, 0, 22, 20⟩
private theorem valid315 : OrdinaryEvidence p315 Degree22Ordinary.domain := extract 315 p315 rfl

private def p316 : TraceProfile := ⟨⟨11, 7, (20343/65536), (10829/32768), (18421/65536), (1935660435/10000000000), ⟨(85/64), (87/64)⟩⟩, 0, 22, 20⟩
private theorem valid316 : OrdinaryEvidence p316 Degree22Ordinary.domain := extract 316 p316 rfl

private def p317 : TraceProfile := ⟨⟨11, 7, (5411/16384), (21239/65536), (17157/65536), (2502978199/10000000000), ⟨(45/32), (93/64)⟩⟩, 0, 22, 20⟩
private theorem valid317 : OrdinaryEvidence p317 Degree22Ordinary.domain := extract 317 p317 rfl

private def p318 : TraceProfile := ⟨⟨11, 7, (22117/65536), (21077/65536), (8361/32768), (2686595051/10000000000), ⟨(23/16), (95/64)⟩⟩, 0, 22, 20⟩
private theorem valid318 : OrdinaryEvidence p318 Degree22Ordinary.domain := extract 318 p318 rfl

private def p319 : TraceProfile := ⟨⟨11, 7, (22603/65536), (20829/65536), (16093/65536), (2973976070/10000000000), ⟨(95/64), (49/32)⟩⟩, 0, 22, 20⟩
private theorem valid319 : OrdinaryEvidence p319 Degree22Ordinary.domain := extract 319 p319 rfl

private def p320 : TraceProfile := ⟨⟨11, 7, (22603/65536), (5165/16384), (7845/32768), (3186019414/10000000000), ⟨(97/64), (25/16)⟩⟩, 0, 22, 20⟩
private theorem valid320 : OrdinaryEvidence p320 Degree22Ordinary.domain := extract 320 p320 rfl

private def p321 : TraceProfile := ⟨⟨11, 7, (10763/32768), (10639/32768), (4317/16384), (2409550290/10000000000), ⟨(45/32), (23/16)⟩⟩, 0, 22, 20⟩
private theorem valid321 : OrdinaryEvidence p321 Degree22Ordinary.domain := extract 321 p321 rfl

private def p324 : TraceProfile := ⟨⟨11, 7, (10881/32768), (21199/65536), (17047/65536), (2502372772/10000000000), ⟨(91/64), (93/64)⟩⟩, 0, 22, 20⟩
private theorem valid324 : OrdinaryEvidence p324 Degree22Ordinary.domain := extract 324 p324 rfl

private def p327 : TraceProfile := ⟨⟨11, 7, (21999/65536), (10559/32768), (16829/65536), (2594557637/10000000000), ⟨(23/16), (47/32)⟩⟩, 0, 22, 20⟩
private theorem valid327 : OrdinaryEvidence p327 Degree22Ordinary.domain := extract 327 p327 rfl

private def p330 : TraceProfile := ⟨⟨11, 7, (22235/65536), (5259/16384), (16615/65536), (2686138361/10000000000), ⟨(93/64), (95/64)⟩⟩, 0, 22, 20⟩
private theorem valid330 : OrdinaryEvidence p330 Degree22Ordinary.domain := extract 330 p330 rfl

private def p334 : TraceProfile := ⟨⟨11, 7, (6849/16384), (10639/32768), (20203/65536), (1800265020/10000000000), ⟨(45/32), (23/16)⟩⟩, 0, 22, 20⟩
private theorem valid334 : OrdinaryEvidence p334 Degree22Ordinary.domain := extract 334 p334 rfl

private def p335 : TraceProfile := ⟨⟨11, 7, (27697/65536), (21199/65536), (19945/65536), (1893458026/10000000000), ⟨(91/64), (93/64)⟩⟩, 0, 22, 20⟩
private theorem valid335 : OrdinaryEvidence p335 Degree22Ordinary.domain := extract 335 p335 rfl

private def p336 : TraceProfile := ⟨⟨11, 7, (13999/32768), (10559/32768), (9845/32768), (1986095968/10000000000), ⟨(23/16), (47/32)⟩⟩, 0, 22, 20⟩
private theorem valid336 : OrdinaryEvidence p336 Degree22Ordinary.domain := extract 336 p336 rfl

private def p337 : TraceProfile := ⟨⟨11, 7, (28299/65536), (5259/16384), (1215/4096), (2078019562/10000000000), ⟨(93/64), (95/64)⟩⟩, 0, 22, 20⟩
private theorem valid337 : OrdinaryEvidence p337 Degree22Ordinary.domain := extract 337 p337 rfl

private def p338 : TraceProfile := ⟨⟨11, 7, (28767/65536), (20871/65536), (18949/65536), (2270162129/10000000000), ⟨(95/64), (97/64)⟩⟩, 0, 22, 20⟩
private theorem valid338 : OrdinaryEvidence p338 Degree22Ordinary.domain := extract 338 p338 rfl

private def p341 : TraceProfile := ⟨⟨11, 7, (28767/65536), (20787/65536), (9355/32768), (2382910525/10000000000), ⟨(3/2), (49/32)⟩⟩, 0, 22, 20⟩
private theorem valid341 : OrdinaryEvidence p341 Degree22Ordinary.domain := extract 341 p341 rfl

private def p344 : TraceProfile := ⟨⟨11, 7, (28767/65536), (10351/32768), (9237/32768), (2494718078/10000000000), ⟨(97/64), (99/64)⟩⟩, 0, 22, 20⟩
private theorem valid344 : OrdinaryEvidence p344 Degree22Ordinary.domain := extract 344 p344 rfl

private def p347 : TraceProfile := ⟨⟨11, 7, (28767/65536), (20617/65536), (18241/65536), (2605527638/10000000000), ⟨(49/32), (25/16)⟩⟩, 0, 22, 20⟩
private theorem valid347 : OrdinaryEvidence p347 Degree22Ordinary.domain := extract 347 p347 rfl

private def p350 : TraceProfile := ⟨⟨11, 7, (22603/65536), (20871/65536), (4049/16384), (2875133809/10000000000), ⟨(95/64), (97/64)⟩⟩, 0, 22, 20⟩
private theorem valid350 : OrdinaryEvidence p350 Degree22Ordinary.domain := extract 350 p350 rfl

private def p351 : TraceProfile := ⟨⟨11, 7, (22603/65536), (20787/65536), (15991/65536), (2982402522/10000000000), ⟨(3/2), (49/32)⟩⟩, 0, 22, 20⟩
private theorem valid351 : OrdinaryEvidence p351 Degree22Ordinary.domain := extract 351 p351 rfl

private def p352 : TraceProfile := ⟨⟨11, 7, (22603/65536), (10351/32768), (15789/65536), (3088804836/10000000000), ⟨(97/64), (99/64)⟩⟩, 0, 22, 20⟩
private theorem valid352 : OrdinaryEvidence p352 Degree22Ordinary.domain := extract 352 p352 rfl

private def p353 : TraceProfile := ⟨⟨11, 7, (22603/65536), (20617/65536), (15591/65536), (3194224394/10000000000), ⟨(49/32), (25/16)⟩⟩, 0, 22, 20⟩
private theorem valid353 : OrdinaryEvidence p353 Degree22Ordinary.domain := extract 353 p353 rfl

private def p354 : TraceProfile := ⟨⟨11, 7, (22603/65536), (19523/65536), (13347/65536), (4482380861/10000000000), ⟨(55/32), (113/64)⟩⟩, 0, 22, 20⟩
private theorem valid354 : OrdinaryEvidence p354 Degree22Ordinary.domain := extract 354 p354 rfl

private def p355 : TraceProfile := ⟨⟨11, 7, (22603/65536), (19347/65536), (6513/32768), (4669970668/10000000000), ⟨(7/4), (115/64)⟩⟩, 0, 22, 20⟩
private theorem valid355 : OrdinaryEvidence p355 Degree22Ordinary.domain := extract 355 p355 rfl

private def p356 : TraceProfile := ⟨⟨11, 7, (28767/65536), (19127/65536), (12639/65536), (4626844500/10000000000), ⟨(115/64), (117/64)⟩⟩, 0, 22, 20⟩
private theorem valid356 : OrdinaryEvidence p356 Degree22Ordinary.domain := extract 356 p356 rfl

private def p359 : TraceProfile := ⟨⟨11, 7, (28767/65536), (19039/65536), (12489/65536), (4714272895/10000000000), ⟨(29/16), (59/32)⟩⟩, 0, 22, 20⟩
private theorem valid359 : OrdinaryEvidence p359 Degree22Ordinary.domain := extract 359 p359 rfl

private def p362 : TraceProfile := ⟨⟨11, 7, (28767/65536), (18951/65536), (3085/16384), (4803222326/10000000000), ⟨(117/64), (119/64)⟩⟩, 0, 22, 20⟩
private theorem valid362 : OrdinaryEvidence p362 Degree22Ordinary.domain := extract 362 p362 rfl

private def p365 : TraceProfile := ⟨⟨11, 7, (28767/65536), (1179/4096), (6097/32768), (4891807065/10000000000), ⟨(59/32), (15/8)⟩⟩, 0, 22, 20⟩
private theorem valid365 : OrdinaryEvidence p365 Degree22Ordinary.domain := extract 365 p365 rfl

private def p368 : TraceProfile := ⟨⟨11, 7, (22603/65536), (19083/65536), (3141/16384), (4945853605/10000000000), ⟨(115/64), (59/32)⟩⟩, 0, 22, 20⟩
private theorem valid368 : OrdinaryEvidence p368 Degree22Ordinary.domain := extract 368 p368 rfl

private def p369 : TraceProfile := ⟨⟨11, 7, (28767/65536), (20009/65536), (16709/65536), (3354962860/10000000000), ⟨(105/64), (107/64)⟩⟩, 0, 22, 20⟩
private theorem valid369 : OrdinaryEvidence p369 Degree22Ordinary.domain := extract 369 p369 rfl

private def p372 : TraceProfile := ⟨⟨11, 7, (28767/65536), (19921/65536), (2063/8192), (3458364574/10000000000), ⟨(53/32), (27/16)⟩⟩, 0, 22, 20⟩
private theorem valid372 : OrdinaryEvidence p372 Degree22Ordinary.domain := extract 372 p372 rfl

private def p375 : TraceProfile := ⟨⟨11, 7, (28767/65536), (2479/8192), (16301/65536), (3561000827/10000000000), ⟨(107/64), (109/64)⟩⟩, 0, 22, 20⟩
private theorem valid375 : OrdinaryEvidence p375 Degree22Ordinary.domain := extract 375 p375 rfl

private def p378 : TraceProfile := ⟨⟨11, 7, (28767/65536), (617/2048), (16101/65536), (3662698514/10000000000), ⟨(27/16), (55/32)⟩⟩, 0, 22, 20⟩
private theorem valid378 : OrdinaryEvidence p378 Degree22Ordinary.domain := extract 378 p378 rfl

private def p381 : TraceProfile := ⟨⟨11, 7, (28767/65536), (20445/65536), (17787/65536), (2824215311/10000000000), ⟨(25/16), (51/32)⟩⟩, 0, 22, 20⟩
private theorem valid381 : OrdinaryEvidence p381 Degree22Ordinary.domain := extract 381 p381 rfl

private def p384 : TraceProfile := ⟨⟨11, 7, (28767/65536), (10179/32768), (4391/16384), (2932278690/10000000000), ⟨(101/64), (103/64)⟩⟩, 0, 22, 20⟩
private theorem valid384 : OrdinaryEvidence p384 Degree22Ordinary.domain := extract 384 p384 rfl

private def p387 : TraceProfile := ⟨⟨11, 7, (28767/65536), (20271/65536), (8673/32768), (3039306800/10000000000), ⟨(51/32), (13/8)⟩⟩, 0, 22, 20⟩
private theorem valid387 : OrdinaryEvidence p387 Degree22Ordinary.domain := extract 387 p387 rfl

private def p390 : TraceProfile := ⟨⟨11, 7, (28767/65536), (2523/8192), (8565/32768), (3145447027/10000000000), ⟨(103/64), (105/64)⟩⟩, 0, 22, 20⟩
private theorem valid390 : OrdinaryEvidence p390 Degree22Ordinary.domain := extract 390 p390 rfl

private def p394 : TraceProfile := ⟨⟨11, 7, (28767/65536), (19391/65536), (6553/32768), (4360728803/10000000000), ⟨(7/4), (57/32)⟩⟩, 0, 22, 20⟩
private theorem valid394 : OrdinaryEvidence p394 Degree22Ordinary.domain := extract 394 p394 rfl

private def p397 : TraceProfile := ⟨⟨11, 7, (28767/65536), (19303/65536), (3237/16384), (4449357116/10000000000), ⟨(113/64), (115/64)⟩⟩, 0, 22, 20⟩
private theorem valid397 : OrdinaryEvidence p397 Degree22Ordinary.domain := extract 397 p397 rfl

private def p400 : TraceProfile := ⟨⟨11, 7, (28767/65536), (1223/4096), (13429/65536), (4184527693/10000000000), ⟨(55/32), (7/4)⟩⟩, 0, 22, 20⟩
private theorem valid400 : OrdinaryEvidence p400 Degree22Ordinary.domain := extract 400 p400 rfl

private def p403 : TraceProfile := ⟨⟨11, 7, (28767/65536), (19479/65536), (6633/32768), (4272646142/10000000000), ⟨(111/64), (113/64)⟩⟩, 0, 22, 20⟩
private theorem valid403 : OrdinaryEvidence p403 Degree22Ordinary.domain := extract 403 p403 rfl

private def p422 : TraceProfile := ⟨⟨11, 7, (22603/65536), (10201/32768), (15107/65536), (3497582680/10000000000), ⟨(25/16), (103/64)⟩⟩, 0, 22, 20⟩
private theorem valid422 : OrdinaryEvidence p422 Degree22Ordinary.domain := extract 422 p422 rfl

private def p423 : TraceProfile := ⟨⟨11, 7, (22603/65536), (5057/16384), (14733/65536), (3701014226/10000000000), ⟨(51/32), (105/64)⟩⟩, 0, 22, 20⟩
private theorem valid423 : OrdinaryEvidence p423 Degree22Ordinary.domain := extract 423 p423 rfl

private def p425 : TraceProfile := ⟨⟨11, 7, (22603/65536), (20445/65536), (7601/32768), (3402660243/10000000000), ⟨(25/16), (51/32)⟩⟩, 0, 22, 20⟩
private theorem valid425 : OrdinaryEvidence p425 Degree22Ordinary.domain := extract 425 p425 rfl

private def p426 : TraceProfile := ⟨⟨11, 7, (22603/65536), (10179/32768), (3753/16384), (3505621871/10000000000), ⟨(101/64), (103/64)⟩⟩, 0, 22, 20⟩
private theorem valid426 : OrdinaryEvidence p426 Degree22Ordinary.domain := extract 426 p426 rfl

private def p427 : TraceProfile := ⟨⟨11, 7, (22603/65536), (20271/65536), (14825/65536), (3607698978/10000000000), ⟨(51/32), (13/8)⟩⟩, 0, 22, 20⟩
private theorem valid427 : OrdinaryEvidence p427 Degree22Ordinary.domain := extract 427 p427 rfl

private def p429 : TraceProfile := ⟨⟨11, 7, (22603/65536), (2523/8192), (14641/65536), (3708903693/10000000000), ⟨(103/64), (105/64)⟩⟩, 0, 22, 20⟩
private theorem valid429 : OrdinaryEvidence p429 Degree22Ordinary.domain := extract 429 p429 rfl

private def p431 : TraceProfile := ⟨⟨11, 7, (22603/65536), (19965/65536), (14193/65536), (3999960300/10000000000), ⟨(105/64), (27/16)⟩⟩, 0, 22, 20⟩
private theorem valid431 : OrdinaryEvidence p431 Degree22Ordinary.domain := extract 431 p431 rfl

private def p434 : TraceProfile := ⟨⟨11, 7, (22603/65536), (4947/16384), (13847/65536), (4195280088/10000000000), ⟨(107/64), (55/32)⟩⟩, 0, 22, 20⟩
private theorem valid434 : OrdinaryEvidence p434 Degree22Ordinary.domain := extract 434 p434 rfl

private def p437 : TraceProfile := ⟨⟨11, 7, (22603/65536), (2479/8192), (3483/16384), (4105680633/10000000000), ⟨(107/64), (109/64)⟩⟩, 0, 22, 20⟩
private theorem valid437 : OrdinaryEvidence p437 Degree22Ordinary.domain := extract 437 p437 rfl

private def p438 : TraceProfile := ⟨⟨11, 7, (22603/65536), (617/2048), (6881/32768), (4202820197/10000000000), ⟨(27/16), (55/32)⟩⟩, 0, 22, 20⟩
private theorem valid438 : OrdinaryEvidence p438 Degree22Ordinary.domain := extract 438 p438 rfl

private def p439 : TraceProfile := ⟨⟨11, 7, (22603/65536), (20009/65536), (14281/65536), (3908867859/10000000000), ⟨(105/64), (107/64)⟩⟩, 0, 22, 20⟩
private theorem valid439 : OrdinaryEvidence p439 Degree22Ordinary.domain := extract 439 p439 rfl

private def p440 : TraceProfile := ⟨⟨11, 7, (22603/65536), (19921/65536), (7053/32768), (4007600226/10000000000), ⟨(53/32), (27/16)⟩⟩, 0, 22, 20⟩
private theorem valid440 : OrdinaryEvidence p440 Degree22Ordinary.domain := extract 440 p440 rfl

private def p449 : TraceProfile := ⟨⟨11, 7, (22603/65536), (1223/4096), (13429/65536), (4394792939/10000000000), ⟨(55/32), (7/4)⟩⟩, 0, 22, 20⟩
private theorem valid449 : OrdinaryEvidence p449 Degree22Ordinary.domain := extract 449 p449 rfl

private def p450 : TraceProfile := ⟨⟨11, 7, (22603/65536), (19479/65536), (6633/32768), (4489721338/10000000000), ⟨(111/64), (113/64)⟩⟩, 0, 22, 20⟩
private theorem valid450 : OrdinaryEvidence p450 Degree22Ordinary.domain := extract 450 p450 rfl

private def p451 : TraceProfile := ⟨⟨11, 7, (22603/65536), (18907/65536), (12267/65536), (5126311855/10000000000), ⟨(117/64), (15/8)⟩⟩, 0, 22, 20⟩
private theorem valid451 : OrdinaryEvidence p451 Degree22Ordinary.domain := extract 451 p451 rfl

private def p458 : TraceProfile := ⟨⟨11, 7, (28767/65536), (9323/32768), (5919/32768), (5185301293/10000000000), ⟨(15/8), (123/64)⟩⟩, 0, 22, 20⟩
private theorem valid458 : OrdinaryEvidence p458 Degree22Ordinary.domain := extract 458 p458 rfl

private def p459 : TraceProfile := ⟨⟨11, 7, (28767/65536), (18473/65536), (13529/65536), (5084970862/10000000000), ⟨(61/32), (125/64)⟩⟩, 0, 22, 20⟩
private theorem valid459 : OrdinaryEvidence p459 Degree22Ordinary.domain := extract 459 p459 rfl

private def p460 : TraceProfile := ⟨⟨11, 7, (28767/65536), (2277/8192), (13065/65536), (5350927704/10000000000), ⟨(125/64), 2⟩⟩, 0, 22, 20⟩
private theorem valid460 : OrdinaryEvidence p460 Degree22Ordinary.domain := extract 460 p460 rfl

private def p461 : TraceProfile := ⟨⟨11, 7, (28767/65536), (9023/32768), (12767/65536), (5524878490/10000000000), ⟨(127/64), (65/32)⟩⟩, 0, 22, 20⟩
private theorem valid461 : OrdinaryEvidence p461 Degree22Ordinary.domain := extract 461 p461 rfl

private def p462 : TraceProfile := ⟨⟨11, 7, (28767/65536), (17793/65536), (12337/65536), (5780928087/10000000000), ⟨(65/32), (133/64)⟩⟩, 0, 22, 20⟩
private theorem valid462 : OrdinaryEvidence p462 Degree22Ordinary.domain := extract 462 p462 rfl

private def p463 : TraceProfile := ⟨⟨11, 7, (28767/65536), (17627/65536), (12061/65536), (5948398478/10000000000), ⟨(33/16), (135/64)⟩⟩, 0, 22, 20⟩
private theorem valid463 : OrdinaryEvidence p463 Degree22Ordinary.domain := extract 463 p463 rfl

private def p464 : TraceProfile := ⟨⟨11, 7, (28767/65536), (17381/65536), (5831/32768), (6195014121/10000000000), ⟨(135/64), (69/32)⟩⟩, 0, 22, 20⟩
private theorem valid464 : OrdinaryEvidence p464 Degree22Ordinary.domain := extract 464 p464 rfl

private def p465 : TraceProfile := ⟨⟨11, 7, (28767/65536), (17219/65536), (11405/65536), (6356486599/10000000000), ⟨(137/64), (35/16)⟩⟩, 0, 22, 20⟩
private theorem valid465 : OrdinaryEvidence p465 Degree22Ordinary.domain := extract 465 p465 rfl

private def p466 : TraceProfile := ⟨⟨11, 7, (28767/65536), (16979/65536), (11035/65536), (6594323967/10000000000), ⟨(35/16), (143/64)⟩⟩, 0, 22, 20⟩
private theorem valid466 : OrdinaryEvidence p466 Degree22Ordinary.domain := extract 466 p466 rfl

private def p467 : TraceProfile := ⟨⟨11, 7, (28767/65536), (8411/32768), (10797/65536), (6750066711/10000000000), ⟨(71/32), (145/64)⟩⟩, 0, 22, 20⟩
private theorem valid467 : OrdinaryEvidence p467 Degree22Ordinary.domain := extract 467 p467 rfl

private def p468 : TraceProfile := ⟨⟨11, 7, (28767/65536), (16589/65536), (10453/65536), (6979759457/10000000000), ⟨(145/64), (37/16)⟩⟩, 0, 22, 20⟩
private theorem valid468 : OrdinaryEvidence p468 Degree22Ordinary.domain := extract 468 p468 rfl

private def p469 : TraceProfile := ⟨⟨11, 7, (28767/65536), (4109/16384), (1279/8192), (7130249940/10000000000), ⟨(147/64), (75/32)⟩⟩, 0, 22, 20⟩
private theorem valid469 : OrdinaryEvidence p469 Degree22Ordinary.domain := extract 469 p469 rfl

private def p470 : TraceProfile := ⟨⟨11, 7, (28767/65536), (8105/32768), (9913/65536), (7352130400/10000000000), ⟨(75/32), (153/64)⟩⟩, 0, 22, 20⟩
private theorem valid470 : OrdinaryEvidence p470 Degree22Ordinary.domain := extract 470 p470 rfl

private def p471 : TraceProfile := ⟨⟨11, 7, (28767/65536), (8031/32768), (9707/65536), (7497592091/10000000000), ⟨(19/8), (155/64)⟩⟩, 0, 22, 20⟩
private theorem valid471 : OrdinaryEvidence p471 Degree22Ordinary.domain := extract 471 p471 rfl

private def p472 : TraceProfile := ⟨⟨11, 7, (28767/65536), (15843/65536), (9409/65536), (7712214728/10000000000), ⟨(155/64), (79/32)⟩⟩, 0, 22, 20⟩
private theorem valid472 : OrdinaryEvidence p472 Degree22Ordinary.domain := extract 472 p472 rfl

private def p473 : TraceProfile := ⟨⟨11, 7, (28767/65536), (15699/65536), (4609/32768), (7852952564/10000000000), ⟨(157/64), (5/2)⟩⟩, 0, 22, 20⟩
private theorem valid473 : OrdinaryEvidence p473 Degree22Ordinary.domain := extract 473 p473 rfl

private def p474 : TraceProfile := ⟨⟨11, 7, (28767/65536), (18689/65536), (2977/16384), (5068688190/10000000000), ⟨(15/8), (61/32)⟩⟩, 0, 22, 20⟩
private theorem valid474 : OrdinaryEvidence p474 Degree22Ordinary.domain := extract 474 p474 rfl

private def p477 : TraceProfile := ⟨⟨11, 7, (28767/65536), (18603/65536), (11769/65536), (5156711505/10000000000), ⟨(121/64), (123/64)⟩⟩, 0, 22, 20⟩
private theorem valid477 : OrdinaryEvidence p477 Degree22Ordinary.domain := extract 477 p477 rfl

private def p480 : TraceProfile := ⟨⟨11, 7, (28767/65536), (4629/16384), (11631/65536), (5245592181/10000000000), ⟨(61/32), (31/16)⟩⟩, 0, 22, 20⟩
private theorem valid480 : OrdinaryEvidence p480 Degree22Ordinary.domain := extract 480 p480 rfl

private def p483 : TraceProfile := ⟨⟨11, 7, (28767/65536), (9215/32768), (1437/8192), (5333479555/10000000000), ⟨(123/64), (125/64)⟩⟩, 0, 22, 20⟩
private theorem valid483 : OrdinaryEvidence p483 Degree22Ordinary.domain := extract 483 p483 rfl

private def p486 : TraceProfile := ⟨⟨11, 7, (28767/65536), (9129/32768), (351/2048), (5508740672/10000000000), ⟨(125/64), (127/64)⟩⟩, 0, 22, 20⟩
private theorem valid486 : OrdinaryEvidence p486 Degree22Ordinary.domain := extract 486 p486 rfl

private def p489 : TraceProfile := ⟨⟨11, 7, (28767/65536), (18173/65536), (5551/32768), (5598200117/10000000000), ⟨(63/32), 2⟩⟩, 0, 22, 20⟩
private theorem valid489 : OrdinaryEvidence p489 Degree22Ordinary.domain := extract 489 p489 rfl

private def p492 : TraceProfile := ⟨⟨11, 7, (28767/65536), (2261/8192), (10975/65536), (5685655499/10000000000), ⟨(127/64), (129/64)⟩⟩, 0, 22, 20⟩
private theorem valid492 : OrdinaryEvidence p492 Degree22Ordinary.domain := extract 492 p492 rfl

private def p495 : TraceProfile := ⟨⟨11, 7, (28767/65536), (18003/65536), (5425/32768), (5772753788/10000000000), ⟨2, (65/32)⟩⟩, 0, 22, 20⟩
private theorem valid495 : OrdinaryEvidence p495 Degree22Ordinary.domain := extract 495 p495 rfl

private def p498 : TraceProfile := ⟨⟨11, 7, (28767/65536), (17835/65536), (2651/16384), (5949833753/10000000000), ⟨(65/32), (33/16)⟩⟩, 0, 22, 20⟩
private theorem valid498 : OrdinaryEvidence p498 Degree22Ordinary.domain := extract 498 p498 rfl

private def p501 : TraceProfile := ⟨⟨11, 7, (28767/65536), (2219/8192), (12267/65536), (5786956160/10000000000), ⟨(131/64), (133/64)⟩⟩, 0, 22, 20⟩
private theorem valid501 : OrdinaryEvidence p501 Degree22Ordinary.domain := extract 501 p501 rfl

private def p504 : TraceProfile := ⟨⟨11, 7, (28767/65536), (17669/65536), (12129/65536), (5870942842/10000000000), ⟨(33/16), (67/32)⟩⟩, 0, 22, 20⟩
private theorem valid504 : OrdinaryEvidence p504 Degree22Ordinary.domain := extract 504 p504 rfl

private def p507 : TraceProfile := ⟨⟨11, 7, (28767/65536), (8793/32768), (11993/65536), (5954336536/10000000000), ⟨(133/64), (135/64)⟩⟩, 0, 22, 20⟩
private theorem valid507 : OrdinaryEvidence p507 Degree22Ordinary.domain := extract 507 p507 rfl

private def p510 : TraceProfile := ⟨⟨11, 7, (28767/65536), (8711/32768), (11727/65536), (6119231937/10000000000), ⟨(135/64), (137/64)⟩⟩, 0, 22, 20⟩
private theorem valid510 : OrdinaryEvidence p510 Degree22Ordinary.domain := extract 510 p510 rfl

private def p513 : TraceProfile := ⟨⟨11, 7, (28767/65536), (4335/16384), (11597/65536), (6200827751/10000000000), ⟨(17/8), (69/32)⟩⟩, 0, 22, 20⟩
private theorem valid513 : OrdinaryEvidence p513 Degree22Ordinary.domain := extract 513 p513 rfl

private def p516 : TraceProfile := ⟨⟨11, 7, (28767/65536), (17259/65536), (11469/65536), (6281810329/10000000000), ⟨(137/64), (139/64)⟩⟩, 0, 22, 20⟩
private theorem valid516 : OrdinaryEvidence p516 Degree22Ordinary.domain := extract 516 p516 rfl

private def p519 : TraceProfile := ⟨⟨11, 7, (28767/65536), (17179/65536), (5671/32768), (6362209155/10000000000), ⟨(69/32), (35/16)⟩⟩, 0, 22, 20⟩
private theorem valid519 : OrdinaryEvidence p519 Degree22Ordinary.domain := extract 519 p519 rfl

private def p556 : TraceProfile := ⟨⟨11, 7, (28767/65536), (17019/65536), (1387/8192), (6521260340/10000000000), ⟨(35/16), (71/32)⟩⟩, 0, 22, 20⟩
private theorem valid556 : OrdinaryEvidence p556 Degree22Ordinary.domain := extract 556 p556 rfl

private def p559 : TraceProfile := ⟨⟨11, 7, (28767/65536), (4235/16384), (10975/65536), (6599946839/10000000000), ⟨(141/64), (143/64)⟩⟩, 0, 22, 20⟩
private theorem valid559 : OrdinaryEvidence p559 Degree22Ordinary.domain := extract 559 p559 rfl

private def p562 : TraceProfile := ⟨⟨11, 7, (28767/65536), (16861/65536), (1357/8192), (6678098402/10000000000), ⟨(71/32), (9/4)⟩⟩, 0, 22, 20⟩
private theorem valid562 : OrdinaryEvidence p562 Degree22Ordinary.domain := extract 562 p562 rfl

private def p565 : TraceProfile := ⟨⟨11, 7, (28767/65536), (16783/65536), (10739/65536), (6755648100/10000000000), ⟨(143/64), (145/64)⟩⟩, 0, 22, 20⟩
private theorem valid565 : OrdinaryEvidence p565 Degree22Ordinary.domain := extract 565 p565 rfl

private def p572 : TraceProfile := ⟨⟨11, 7, (28767/65536), (16627/65536), (5255/32768), (6909229075/10000000000), ⟨(145/64), (147/64)⟩⟩, 0, 22, 20⟩
private theorem valid572 : OrdinaryEvidence p572 Degree22Ordinary.domain := extract 572 p572 rfl

private def p575 : TraceProfile := ⟨⟨11, 7, (28767/65536), (8275/32768), (10397/65536), (6985245977/10000000000), ⟨(73/32), (37/16)⟩⟩, 0, 22, 20⟩
private theorem valid575 : OrdinaryEvidence p575 Degree22Ordinary.domain := extract 575 p575 rfl

private def p584 : TraceProfile := ⟨⟨11, 7, (12193/32768), (21997/65536), (4915/16384), (1165812091/10000000000), ⟨(5/4), (41/32)⟩⟩, 0, 22, 20⟩
private theorem valid584 : OrdinaryEvidence p584 Degree22Ordinary.domain := extract 584 p584 rfl

private def p587 : TraceProfile := ⟨⟨11, 7, (24687/65536), (21933/65536), (19405/65536), (1282367844/10000000000), ⟨(81/64), (83/64)⟩⟩, 0, 22, 20⟩
private theorem valid587 : OrdinaryEvidence p587 Degree22Ordinary.domain := extract 587 p587 rfl

private def p597 : TraceProfile := ⟨⟨11, 7, (6435/16384), (10847/32768), (18541/65536), (1598740316/10000000000), ⟨(85/64), (43/32)⟩⟩, 0, 22, 20⟩
private theorem valid597 : OrdinaryEvidence p597 Degree22Ordinary.domain := extract 597 p597 rfl

private def p601 : TraceProfile := ⟨⟨11, 7, (26041/65536), (21621/65536), (9151/32768), (1714264410/10000000000), ⟨(43/32), (87/64)⟩⟩, 0, 22, 20⟩
private theorem valid601 : OrdinaryEvidence p601 Degree22Ordinary.domain := extract 601 p601 rfl

private def p607 : TraceProfile := ⟨⟨41, 25, (28547/65536), (19827/65536), (2017/8192), (1764254224/10000000000), ⟨(175/128), (177/128)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid607 : OrdinaryEvidence p607 Degree22Ordinary.domain := extract 607 p607 rfl

private def p609 : TraceProfile := ⟨⟨11, 7, (10467/32768), (671/2048), (8917/32768), (2126735359/10000000000), ⟨(11/8), (89/64)⟩⟩, 0, 22, 20⟩
private theorem valid609 : OrdinaryEvidence p609 Degree22Ordinary.domain := extract 609 p609 rfl

private def p615 : TraceProfile := ⟨⟨41, 25, (3609/8192), (19757/65536), (15935/65536), (1857669775/10000000000), ⟨(177/128), (179/128)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid615 : OrdinaryEvidence p615 Degree22Ordinary.domain := extract 615 p615 rfl

private def p617 : TraceProfile := ⟨⟨11, 7, (21171/65536), (21395/65536), (17605/65536), (2221543294/10000000000), ⟨(89/64), (45/32)⟩⟩, 0, 22, 20⟩
private theorem valid617 : OrdinaryEvidence p617 Degree22Ordinary.domain := extract 617 p617 rfl

private def p620 : TraceProfile := ⟨⟨11, 7, (24235/65536), (5507/16384), (19789/65536), (1015075087/10000000000), ⟨(5/4), (81/64)⟩⟩, 0, 22, 20⟩
private theorem valid620 : OrdinaryEvidence p620 Degree22Ordinary.domain := extract 620 p620 rfl

private def p624 : TraceProfile := ⟨⟨11, 7, (3067/8192), (21965/65536), (4883/16384), (1132465883/10000000000), ⟨(81/64), (41/32)⟩⟩, 0, 22, 20⟩
private theorem valid624 : OrdinaryEvidence p624 Degree22Ordinary.domain := extract 624 p624 rfl

private def p630 : TraceProfile := ⟨⟨41, 25, (13625/32768), (20093/65536), (16967/65536), (1384056028/10000000000), ⟨(167/128), (169/128)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid630 : OrdinaryEvidence p630 Degree22Ordinary.domain := extract 630 p630 rfl

private def p633 : TraceProfile := ⟨⟨11, 7, (25439/65536), (5441/16384), (587/2048), (1481929598/10000000000), ⟨(21/16), (85/64)⟩⟩, 0, 22, 20⟩
private theorem valid633 : OrdinaryEvidence p633 Degree22Ordinary.domain := extract 633 p633 rfl

private def p639 : TraceProfile := ⟨⟨41, 25, (26925/65536), (5039/16384), (8591/32768), (1287404797/10000000000), ⟨(165/128), (167/128)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid639 : OrdinaryEvidence p639 Degree22Ordinary.domain := extract 639 p639 rfl

private def p642 : TraceProfile := ⟨⟨11, 7, (12569/32768), (21833/65536), (9515/32768), (1365589535/10000000000), ⟨(83/64), (21/16)⟩⟩, 0, 22, 20⟩
private theorem valid642 : OrdinaryEvidence p642 Degree22Ordinary.domain := extract 642 p642 rfl

private def p647 : TraceProfile := ⟨⟨41, 25, (27899/65536), (19963/65536), (8273/32768), (1575385762/10000000000), ⟨(171/128), (173/128)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid647 : OrdinaryEvidence p647 Degree22Ordinary.domain := extract 647 p647 rfl

private def p651 : TraceProfile := ⟨⟨41, 25, (28223/65536), (19895/65536), (16339/65536), (1670247349/10000000000), ⟨(173/128), (175/128)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid651 : OrdinaryEvidence p651 Degree22Ordinary.domain := extract 651 p651 rfl

private def p659 : TraceProfile := ⟨⟨41, 25, (26601/65536), (2527/8192), (17399/65536), (1190208876/10000000000), ⟨(163/128), (165/128)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid659 : OrdinaryEvidence p659 Degree22Ordinary.domain := extract 659 p659 rfl

private def p663 : TraceProfile := ⟨⟨41, 25, (26277/65536), (20275/65536), (4405/16384), (1092205535/10000000000), ⟨(161/128), (163/128)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid663 : OrdinaryEvidence p663 Degree22Ordinary.domain := extract 663 p663 rfl

private def p671 : TraceProfile := ⟨⟨41, 25, (26439/65536), (10123/32768), (17509/65536), (1141271770/10000000000), ⟨(81/64), (41/32)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid671 : OrdinaryEvidence p671 Degree22Ordinary.domain := extract 671 p671 rfl

private def p674 : TraceProfile := ⟨⟨41, 25, (1693/4096), (5031/16384), (8537/32768), (1335852145/10000000000), ⟨(83/64), (21/16)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid674 : OrdinaryEvidence p674 Degree22Ordinary.domain := extract 674 p674 rfl

private def p677 : TraceProfile := ⟨⟨41, 25, (6853/16384), (20061/65536), (4215/16384), (1432203068/10000000000), ⟨(21/16), (85/64)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid677 : OrdinaryEvidence p677 Degree22Ordinary.domain := extract 677 p677 rfl

private def p683 : TraceProfile := ⟨⟨41, 25, (28061/65536), (19929/65536), (8221/32768), (1622924017/10000000000), ⟨(43/32), (87/64)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid683 : OrdinaryEvidence p683 Degree22Ordinary.domain := extract 683 p683 rfl

private def p686 : TraceProfile := ⟨⟨41, 25, (3467/8192), (4999/16384), (8325/32768), (1527871881/10000000000), ⟨(85/64), (43/32)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid686 : OrdinaryEvidence p686 Degree22Ordinary.domain := extract 686 p686 rfl

private def p698 : TraceProfile := ⟨⟨11, 7, (21407/65536), (10659/32768), (17379/65536), (2315689659/10000000000), ⟨(45/32), (91/64)⟩⟩, 0, 22, 20⟩
private theorem valid698 : OrdinaryEvidence p698 Degree22Ordinary.domain := extract 698 p698 rfl

private def p702 : TraceProfile := ⟨⟨11, 7, (5411/16384), (21239/65536), (17157/65536), (2409126606/10000000000), ⟨(91/64), (23/16)⟩⟩, 0, 22, 20⟩
private theorem valid702 : OrdinaryEvidence p702 Degree22Ordinary.domain := extract 702 p702 rfl

private def p707 : TraceProfile := ⟨⟨41, 25, (29521/65536), (19613/65536), (15541/65536), (2042734764/10000000000), ⟨(181/128), (183/128)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid707 : OrdinaryEvidence p707 Degree22Ordinary.domain := extract 707 p707 rfl

private def p715 : TraceProfile := ⟨⟨41, 25, (13057/32768), (1269/4096), (17731/65536), (1043055435/10000000000), ⟨(5/4), (81/64)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid715 : OrdinaryEvidence p715 Degree22Ordinary.domain := extract 715 p715 rfl

private def p725 : TraceProfile := ⟨⟨11, 7, (20461/65536), (21621/65536), (9151/32768), (1935113985/10000000000), ⟨(43/32), (87/64)⟩⟩, 0, 22, 20⟩
private theorem valid725 : OrdinaryEvidence p725 Degree22Ordinary.domain := extract 725 p725 rfl

private def p728 : TraceProfile := ⟨⟨41, 25, (14355/32768), (1237/4096), (16035/65536), (1811029605/10000000000), ⟨(11/8), (89/64)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid728 : OrdinaryEvidence p728 Degree22Ordinary.domain := extract 728 p728 rfl

private def p735 : TraceProfile := ⟨⟨11, 7, (9935/32768), (21799/65536), (9453/32768), (1741484314/10000000000), ⟨(83/64), (85/64)⟩⟩, 0, 22, 20⟩
private theorem valid735 : OrdinaryEvidence p735 Degree22Ordinary.domain := extract 735 p735 rfl

private def p741 : TraceProfile := ⟨⟨11, 7, (9639/32768), (21965/65536), (4883/16384), (1545852042/10000000000), ⟨(5/4), (83/64)⟩⟩, 0, 22, 20⟩
private theorem valid741 : OrdinaryEvidence p741 Degree22Ordinary.domain := extract 741 p741 rfl

private def p743 : TraceProfile := ⟨⟨41, 25, (29589/65536), (4885/16384), (15349/65536), (2152833420/10000000000), ⟨(183/128), (185/128)⟩⟩, (1415/16384), (2222/100), 20⟩
private theorem valid743 : OrdinaryEvidence p743 Degree22Ordinary.domain := extract 743 p743 rfl

private def p755 : TraceProfile := ⟨⟨11, 7, (11295/32768), (1307/4096), (4075/16384), (2776673803/10000000000), ⟨(95/64), (3/2)⟩⟩, 0, 22, 20⟩
private theorem valid755 : OrdinaryEvidence p755 Degree22Ordinary.domain := extract 755 p755 rfl

private def p761 : TraceProfile := ⟨⟨11, 7, (28767/65536), (121/512), (8941/65536), (8060578184/10000000000), ⟨(5/2), (163/64)⟩⟩, 0, 22, 20⟩
private theorem valid761 : OrdinaryEvidence p761 Degree22Ordinary.domain := extract 761 p761 rfl

private def p762 : TraceProfile := ⟨⟨11, 7, (28767/65536), (15349/65536), (8763/65536), (8196909837/10000000000), ⟨(81/32), (165/64)⟩⟩, 0, 22, 20⟩
private theorem valid762 : OrdinaryEvidence p762 Degree22Ordinary.domain := extract 762 p762 rfl

def ordinary : OrdinaryTable 22 :=
  ⟨Degree22Ordinary.domain, by decide +kernel, by decide +kernel, fun id =>
    (if id<309 then (if id<103 then (if id<45 then (if id<17 then (if id<8 then (if id<4 then (if id<2 then (if id<1 then (if id=0 then some ⟨p0,valid0⟩ else none) else (if id=1 then some ⟨p1,valid1⟩ else none)) else (if id<3 then (if id=2 then some ⟨p2,valid2⟩ else none) else (if id=3 then some ⟨p3,valid3⟩ else none))) else (if id<6 then (if id<5 then (if id=4 then some ⟨p4,valid4⟩ else none) else (if id=5 then some ⟨p5,valid5⟩ else none)) else (if id<7 then (if id=6 then some ⟨p6,valid6⟩ else none) else (if id=7 then some ⟨p7,valid7⟩ else none)))) else (if id<13 then (if id<10 then (if id<9 then (if id=8 then some ⟨p8,valid8⟩ else none) else (if id=9 then some ⟨p9,valid9⟩ else none)) else (if id<12 then (if id=10 then some ⟨p10,valid10⟩ else none) else (if id=12 then some ⟨p12,valid12⟩ else none))) else (if id<15 then (if id<14 then (if id=13 then some ⟨p13,valid13⟩ else none) else (if id=14 then some ⟨p14,valid14⟩ else none)) else (if id<16 then (if id=15 then some ⟨p15,valid15⟩ else none) else (if id=16 then some ⟨p16,valid16⟩ else none))))) else (if id<29 then (if id<22 then (if id<20 then (if id<19 then (if id=17 then some ⟨p17,valid17⟩ else none) else (if id=19 then some ⟨p19,valid19⟩ else none)) else (if id<21 then (if id=20 then some ⟨p20,valid20⟩ else none) else (if id=21 then some ⟨p21,valid21⟩ else none))) else (if id<24 then (if id<23 then (if id=22 then some ⟨p22,valid22⟩ else none) else (if id=23 then some ⟨p23,valid23⟩ else none)) else (if id<25 then (if id=24 then some ⟨p24,valid24⟩ else none) else (if id=25 then some ⟨p25,valid25⟩ else none)))) else (if id<35 then (if id<31 then (if id<30 then (if id=29 then some ⟨p29,valid29⟩ else none) else (if id=30 then some ⟨p30,valid30⟩ else none)) else (if id<32 then (if id=31 then some ⟨p31,valid31⟩ else none) else (if id=32 then some ⟨p32,valid32⟩ else none))) else (if id<42 then (if id<36 then (if id=35 then some ⟨p35,valid35⟩ else none) else (if id=36 then some ⟨p36,valid36⟩ else none)) else (if id<43 then (if id=42 then some ⟨p42,valid42⟩ else none) else (if id=43 then some ⟨p43,valid43⟩ else none)))))) else (if id<61 then (if id<53 then (if id<49 then (if id<47 then (if id<46 then (if id=45 then some ⟨p45,valid45⟩ else none) else (if id=46 then some ⟨p46,valid46⟩ else none)) else (if id<48 then (if id=47 then some ⟨p47,valid47⟩ else none) else (if id=48 then some ⟨p48,valid48⟩ else none))) else (if id<51 then (if id<50 then (if id=49 then some ⟨p49,valid49⟩ else none) else (if id=50 then some ⟨p50,valid50⟩ else none)) else (if id<52 then (if id=51 then some ⟨p51,valid51⟩ else none) else (if id=52 then some ⟨p52,valid52⟩ else none)))) else (if id<57 then (if id<55 then (if id<54 then (if id=53 then some ⟨p53,valid53⟩ else none) else (if id=54 then some ⟨p54,valid54⟩ else none)) else (if id<56 then (if id=55 then some ⟨p55,valid55⟩ else none) else (if id=56 then some ⟨p56,valid56⟩ else none))) else (if id<59 then (if id<58 then (if id=57 then some ⟨p57,valid57⟩ else none) else (if id=58 then some ⟨p58,valid58⟩ else none)) else (if id<60 then (if id=59 then some ⟨p59,valid59⟩ else none) else (if id=60 then some ⟨p60,valid60⟩ else none))))) else (if id<84 then (if id<69 then (if id<63 then (if id<62 then (if id=61 then some ⟨p61,valid61⟩ else none) else (if id=62 then some ⟨p62,valid62⟩ else none)) else (if id<65 then (if id=63 then some ⟨p63,valid63⟩ else none) else (if id=65 then some ⟨p65,valid65⟩ else none))) else (if id<71 then (if id<70 then (if id=69 then some ⟨p69,valid69⟩ else none) else (if id=70 then some ⟨p70,valid70⟩ else none)) else (if id<72 then (if id=71 then some ⟨p71,valid71⟩ else none) else (if id=72 then some ⟨p72,valid72⟩ else none)))) else (if id<93 then (if id<88 then (if id<86 then (if id=84 then some ⟨p84,valid84⟩ else none) else (if id=86 then some ⟨p86,valid86⟩ else none)) else (if id<90 then (if id=88 then some ⟨p88,valid88⟩ else none) else (if id=90 then some ⟨p90,valid90⟩ else none))) else (if id<97 then (if id<95 then (if id=93 then some ⟨p93,valid93⟩ else none) else (if id=95 then some ⟨p95,valid95⟩ else none)) else (if id<99 then (if id=97 then some ⟨p97,valid97⟩ else none) else (if id<101 then (if id=99 then some ⟨p99,valid99⟩ else none) else (if id=101 then some ⟨p101,valid101⟩ else none)))))))) else (if id<205 then (if id<165 then (if id<128 then (if id<120 then (if id<109 then (if id<107 then (if id=103 then some ⟨p103,valid103⟩ else none) else (if id=107 then some ⟨p107,valid107⟩ else none)) else (if id<118 then (if id=109 then some ⟨p109,valid109⟩ else none) else (if id=118 then some ⟨p118,valid118⟩ else none))) else (if id<124 then (if id<122 then (if id=120 then some ⟨p120,valid120⟩ else none) else (if id=122 then some ⟨p122,valid122⟩ else none)) else (if id<126 then (if id=124 then some ⟨p124,valid124⟩ else none) else (if id=126 then some ⟨p126,valid126⟩ else none)))) else (if id<156 then (if id<142 then (if id<138 then (if id=128 then some ⟨p128,valid128⟩ else none) else (if id=138 then some ⟨p138,valid138⟩ else none)) else (if id<151 then (if id=142 then some ⟨p142,valid142⟩ else none) else (if id=151 then some ⟨p151,valid151⟩ else none))) else (if id<160 then (if id<158 then (if id=156 then some ⟨p156,valid156⟩ else none) else (if id=158 then some ⟨p158,valid158⟩ else none)) else (if id<162 then (if id=160 then some ⟨p160,valid160⟩ else none) else (if id=162 then some ⟨p162,valid162⟩ else none))))) else (if id<194 then (if id<184 then (if id<171 then (if id<168 then (if id=165 then some ⟨p165,valid165⟩ else none) else (if id=168 then some ⟨p168,valid168⟩ else none)) else (if id<181 then (if id=171 then some ⟨p171,valid171⟩ else none) else (if id=181 then some ⟨p181,valid181⟩ else none))) else (if id<190 then (if id<189 then (if id=184 then some ⟨p184,valid184⟩ else none) else (if id=189 then some ⟨p189,valid189⟩ else none)) else (if id<193 then (if id=190 then some ⟨p190,valid190⟩ else none) else (if id=193 then some ⟨p193,valid193⟩ else none)))) else (if id<201 then (if id<198 then (if id<197 then (if id=194 then some ⟨p194,valid194⟩ else none) else (if id=197 then some ⟨p197,valid197⟩ else none)) else (if id<200 then (if id=198 then some ⟨p198,valid198⟩ else none) else (if id=200 then some ⟨p200,valid200⟩ else none))) else (if id<203 then (if id<202 then (if id=201 then some ⟨p201,valid201⟩ else none) else (if id=202 then some ⟨p202,valid202⟩ else none)) else (if id<204 then (if id=203 then some ⟨p203,valid203⟩ else none) else (if id=204 then some ⟨p204,valid204⟩ else none)))))) else (if id<281 then (if id<263 then (if id<252 then (if id<240 then (if id<207 then (if id=205 then some ⟨p205,valid205⟩ else none) else (if id=207 then some ⟨p207,valid207⟩ else none)) else (if id<250 then (if id=240 then some ⟨p240,valid240⟩ else none) else (if id=250 then some ⟨p250,valid250⟩ else none))) else (if id<259 then (if id<255 then (if id=252 then some ⟨p252,valid252⟩ else none) else (if id=255 then some ⟨p255,valid255⟩ else none)) else (if id<261 then (if id=259 then some ⟨p259,valid259⟩ else none) else (if id=261 then some ⟨p261,valid261⟩ else none)))) else (if id<277 then (if id<275 then (if id<274 then (if id=263 then some ⟨p263,valid263⟩ else none) else (if id=274 then some ⟨p274,valid274⟩ else none)) else (if id<276 then (if id=275 then some ⟨p275,valid275⟩ else none) else (if id=276 then some ⟨p276,valid276⟩ else none))) else (if id<279 then (if id<278 then (if id=277 then some ⟨p277,valid277⟩ else none) else (if id=278 then some ⟨p278,valid278⟩ else none)) else (if id<280 then (if id=279 then some ⟨p279,valid279⟩ else none) else (if id=280 then some ⟨p280,valid280⟩ else none))))) else (if id<289 then (if id<285 then (if id<283 then (if id<282 then (if id=281 then some ⟨p281,valid281⟩ else none) else (if id=282 then some ⟨p282,valid282⟩ else none)) else (if id<284 then (if id=283 then some ⟨p283,valid283⟩ else none) else (if id=284 then some ⟨p284,valid284⟩ else none))) else (if id<287 then (if id<286 then (if id=285 then some ⟨p285,valid285⟩ else none) else (if id=286 then some ⟨p286,valid286⟩ else none)) else (if id<288 then (if id=287 then some ⟨p287,valid287⟩ else none) else (if id=288 then some ⟨p288,valid288⟩ else none)))) else (if id<295 then (if id<291 then (if id<290 then (if id=289 then some ⟨p289,valid289⟩ else none) else (if id=290 then some ⟨p290,valid290⟩ else none)) else (if id<292 then (if id=291 then some ⟨p291,valid291⟩ else none) else (if id=292 then some ⟨p292,valid292⟩ else none))) else (if id<301 then (if id<298 then (if id=295 then some ⟨p295,valid295⟩ else none) else (if id=298 then some ⟨p298,valid298⟩ else none)) else (if id<304 then (if id=301 then some ⟨p301,valid301⟩ else none) else (if id<307 then (if id=304 then some ⟨p304,valid304⟩ else none) else (if id=307 then some ⟨p307,valid307⟩ else none))))))))) else (if id<465 then (if id<372 then (if id<338 then (if id<321 then (if id<317 then (if id<315 then (if id<312 then (if id=309 then some ⟨p309,valid309⟩ else none) else (if id=312 then some ⟨p312,valid312⟩ else none)) else (if id<316 then (if id=315 then some ⟨p315,valid315⟩ else none) else (if id=316 then some ⟨p316,valid316⟩ else none))) else (if id<319 then (if id<318 then (if id=317 then some ⟨p317,valid317⟩ else none) else (if id=318 then some ⟨p318,valid318⟩ else none)) else (if id<320 then (if id=319 then some ⟨p319,valid319⟩ else none) else (if id=320 then some ⟨p320,valid320⟩ else none)))) else (if id<334 then (if id<327 then (if id<324 then (if id=321 then some ⟨p321,valid321⟩ else none) else (if id=324 then some ⟨p324,valid324⟩ else none)) else (if id<330 then (if id=327 then some ⟨p327,valid327⟩ else none) else (if id=330 then some ⟨p330,valid330⟩ else none))) else (if id<336 then (if id<335 then (if id=334 then some ⟨p334,valid334⟩ else none) else (if id=335 then some ⟨p335,valid335⟩ else none)) else (if id<337 then (if id=336 then some ⟨p336,valid336⟩ else none) else (if id=337 then some ⟨p337,valid337⟩ else none))))) else (if id<354 then (if id<350 then (if id<344 then (if id<341 then (if id=338 then some ⟨p338,valid338⟩ else none) else (if id=341 then some ⟨p341,valid341⟩ else none)) else (if id<347 then (if id=344 then some ⟨p344,valid344⟩ else none) else (if id=347 then some ⟨p347,valid347⟩ else none))) else (if id<352 then (if id<351 then (if id=350 then some ⟨p350,valid350⟩ else none) else (if id=351 then some ⟨p351,valid351⟩ else none)) else (if id<353 then (if id=352 then some ⟨p352,valid352⟩ else none) else (if id=353 then some ⟨p353,valid353⟩ else none)))) else (if id<362 then (if id<356 then (if id<355 then (if id=354 then some ⟨p354,valid354⟩ else none) else (if id=355 then some ⟨p355,valid355⟩ else none)) else (if id<359 then (if id=356 then some ⟨p356,valid356⟩ else none) else (if id=359 then some ⟨p359,valid359⟩ else none))) else (if id<368 then (if id<365 then (if id=362 then some ⟨p362,valid362⟩ else none) else (if id=365 then some ⟨p365,valid365⟩ else none)) else (if id<369 then (if id=368 then some ⟨p368,valid368⟩ else none) else (if id=369 then some ⟨p369,valid369⟩ else none)))))) else (if id<429 then (if id<397 then (if id<384 then (if id<378 then (if id<375 then (if id=372 then some ⟨p372,valid372⟩ else none) else (if id=375 then some ⟨p375,valid375⟩ else none)) else (if id<381 then (if id=378 then some ⟨p378,valid378⟩ else none) else (if id=381 then some ⟨p381,valid381⟩ else none))) else (if id<390 then (if id<387 then (if id=384 then some ⟨p384,valid384⟩ else none) else (if id=387 then some ⟨p387,valid387⟩ else none)) else (if id<394 then (if id=390 then some ⟨p390,valid390⟩ else none) else (if id=394 then some ⟨p394,valid394⟩ else none)))) else (if id<423 then (if id<403 then (if id<400 then (if id=397 then some ⟨p397,valid397⟩ else none) else (if id=400 then some ⟨p400,valid400⟩ else none)) else (if id<422 then (if id=403 then some ⟨p403,valid403⟩ else none) else (if id=422 then some ⟨p422,valid422⟩ else none))) else (if id<426 then (if id<425 then (if id=423 then some ⟨p423,valid423⟩ else none) else (if id=425 then some ⟨p425,valid425⟩ else none)) else (if id<427 then (if id=426 then some ⟨p426,valid426⟩ else none) else (if id=427 then some ⟨p427,valid427⟩ else none))))) else (if id<450 then (if id<438 then (if id<434 then (if id<431 then (if id=429 then some ⟨p429,valid429⟩ else none) else (if id=431 then some ⟨p431,valid431⟩ else none)) else (if id<437 then (if id=434 then some ⟨p434,valid434⟩ else none) else (if id=437 then some ⟨p437,valid437⟩ else none))) else (if id<440 then (if id<439 then (if id=438 then some ⟨p438,valid438⟩ else none) else (if id=439 then some ⟨p439,valid439⟩ else none)) else (if id<449 then (if id=440 then some ⟨p440,valid440⟩ else none) else (if id=449 then some ⟨p449,valid449⟩ else none)))) else (if id<460 then (if id<458 then (if id<451 then (if id=450 then some ⟨p450,valid450⟩ else none) else (if id=451 then some ⟨p451,valid451⟩ else none)) else (if id<459 then (if id=458 then some ⟨p458,valid458⟩ else none) else (if id=459 then some ⟨p459,valid459⟩ else none))) else (if id<462 then (if id<461 then (if id=460 then some ⟨p460,valid460⟩ else none) else (if id=461 then some ⟨p461,valid461⟩ else none)) else (if id<463 then (if id=462 then some ⟨p462,valid462⟩ else none) else (if id<464 then (if id=463 then some ⟨p463,valid463⟩ else none) else (if id=464 then some ⟨p464,valid464⟩ else none)))))))) else (if id<597 then (if id<495 then (if id<473 then (if id<469 then (if id<467 then (if id<466 then (if id=465 then some ⟨p465,valid465⟩ else none) else (if id=466 then some ⟨p466,valid466⟩ else none)) else (if id<468 then (if id=467 then some ⟨p467,valid467⟩ else none) else (if id=468 then some ⟨p468,valid468⟩ else none))) else (if id<471 then (if id<470 then (if id=469 then some ⟨p469,valid469⟩ else none) else (if id=470 then some ⟨p470,valid470⟩ else none)) else (if id<472 then (if id=471 then some ⟨p471,valid471⟩ else none) else (if id=472 then some ⟨p472,valid472⟩ else none)))) else (if id<483 then (if id<477 then (if id<474 then (if id=473 then some ⟨p473,valid473⟩ else none) else (if id=474 then some ⟨p474,valid474⟩ else none)) else (if id<480 then (if id=477 then some ⟨p477,valid477⟩ else none) else (if id=480 then some ⟨p480,valid480⟩ else none))) else (if id<489 then (if id<486 then (if id=483 then some ⟨p483,valid483⟩ else none) else (if id=486 then some ⟨p486,valid486⟩ else none)) else (if id<492 then (if id=489 then some ⟨p489,valid489⟩ else none) else (if id=492 then some ⟨p492,valid492⟩ else none))))) else (if id<519 then (if id<507 then (if id<501 then (if id<498 then (if id=495 then some ⟨p495,valid495⟩ else none) else (if id=498 then some ⟨p498,valid498⟩ else none)) else (if id<504 then (if id=501 then some ⟨p501,valid501⟩ else none) else (if id=504 then some ⟨p504,valid504⟩ else none))) else (if id<513 then (if id<510 then (if id=507 then some ⟨p507,valid507⟩ else none) else (if id=510 then some ⟨p510,valid510⟩ else none)) else (if id<516 then (if id=513 then some ⟨p513,valid513⟩ else none) else (if id=516 then some ⟨p516,valid516⟩ else none)))) else (if id<565 then (if id<559 then (if id<556 then (if id=519 then some ⟨p519,valid519⟩ else none) else (if id=556 then some ⟨p556,valid556⟩ else none)) else (if id<562 then (if id=559 then some ⟨p559,valid559⟩ else none) else (if id=562 then some ⟨p562,valid562⟩ else none))) else (if id<575 then (if id<572 then (if id=565 then some ⟨p565,valid565⟩ else none) else (if id=572 then some ⟨p572,valid572⟩ else none)) else (if id<584 then (if id=575 then some ⟨p575,valid575⟩ else none) else (if id<587 then (if id=584 then some ⟨p584,valid584⟩ else none) else (if id=587 then some ⟨p587,valid587⟩ else none))))))) else (if id<671 then (if id<630 then (if id<615 then (if id<607 then (if id<601 then (if id=597 then some ⟨p597,valid597⟩ else none) else (if id=601 then some ⟨p601,valid601⟩ else none)) else (if id<609 then (if id=607 then some ⟨p607,valid607⟩ else none) else (if id=609 then some ⟨p609,valid609⟩ else none))) else (if id<620 then (if id<617 then (if id=615 then some ⟨p615,valid615⟩ else none) else (if id=617 then some ⟨p617,valid617⟩ else none)) else (if id<624 then (if id=620 then some ⟨p620,valid620⟩ else none) else (if id=624 then some ⟨p624,valid624⟩ else none)))) else (if id<647 then (if id<639 then (if id<633 then (if id=630 then some ⟨p630,valid630⟩ else none) else (if id=633 then some ⟨p633,valid633⟩ else none)) else (if id<642 then (if id=639 then some ⟨p639,valid639⟩ else none) else (if id=642 then some ⟨p642,valid642⟩ else none))) else (if id<659 then (if id<651 then (if id=647 then some ⟨p647,valid647⟩ else none) else (if id=651 then some ⟨p651,valid651⟩ else none)) else (if id<663 then (if id=659 then some ⟨p659,valid659⟩ else none) else (if id=663 then some ⟨p663,valid663⟩ else none))))) else (if id<715 then (if id<686 then (if id<677 then (if id<674 then (if id=671 then some ⟨p671,valid671⟩ else none) else (if id=674 then some ⟨p674,valid674⟩ else none)) else (if id<683 then (if id=677 then some ⟨p677,valid677⟩ else none) else (if id=683 then some ⟨p683,valid683⟩ else none))) else (if id<702 then (if id<698 then (if id=686 then some ⟨p686,valid686⟩ else none) else (if id=698 then some ⟨p698,valid698⟩ else none)) else (if id<707 then (if id=702 then some ⟨p702,valid702⟩ else none) else (if id=707 then some ⟨p707,valid707⟩ else none)))) else (if id<741 then (if id<728 then (if id<725 then (if id=715 then some ⟨p715,valid715⟩ else none) else (if id=725 then some ⟨p725,valid725⟩ else none)) else (if id<735 then (if id=728 then some ⟨p728,valid728⟩ else none) else (if id=735 then some ⟨p735,valid735⟩ else none))) else (if id<755 then (if id<743 then (if id=741 then some ⟨p741,valid741⟩ else none) else (if id=743 then some ⟨p743,valid743⟩ else none)) else (if id<761 then (if id=755 then some ⟨p755,valid755⟩ else none) else (if id<762 then (if id=761 then some ⟨p761,valid761⟩ else none) else (if id=762 then some ⟨p762,valid762⟩ else none))))))))))⟩

open CriticalRayCertificate.DegreeTwentyTwo in
def critical : CriticalBank := fun id =>
  (if id<392 then (if id<177 then (if id<114 then (if id<82 then (if id<68 then (if id<39 then (if id<34 then (if id<33 then (if id=26 then some ⟨row26,CriticalRayCertificate.DegreeTwentyTwo.valid26⟩ else none) else (if id=33 then some ⟨row33,CriticalRayCertificate.DegreeTwentyTwo.valid33⟩ else none)) else (if id<38 then (if id=34 then some ⟨row34,CriticalRayCertificate.DegreeTwentyTwo.valid34⟩ else none) else (if id=38 then some ⟨row38,CriticalRayCertificate.DegreeTwentyTwo.valid38⟩ else none))) else (if id<64 then (if id<41 then (if id=39 then some ⟨row39,CriticalRayCertificate.DegreeTwentyTwo.valid39⟩ else none) else (if id=41 then some ⟨row41,CriticalRayCertificate.DegreeTwentyTwo.valid41⟩ else none)) else (if id<66 then (if id=64 then some ⟨row64,CriticalRayCertificate.DegreeTwentyTwo.valid64⟩ else none) else (if id<67 then (if id=66 then some ⟨row66,CriticalRayCertificate.DegreeTwentyTwo.valid66⟩ else none) else (if id=67 then some ⟨row67,CriticalRayCertificate.DegreeTwentyTwo.valid67⟩ else none))))) else (if id<77 then (if id<74 then (if id<73 then (if id=68 then some ⟨row68,CriticalRayCertificate.DegreeTwentyTwo.valid68⟩ else none) else (if id=73 then some ⟨row73,CriticalRayCertificate.DegreeTwentyTwo.valid73⟩ else none)) else (if id<75 then (if id=74 then some ⟨row74,CriticalRayCertificate.DegreeTwentyTwo.valid74⟩ else none) else (if id<76 then (if id=75 then some ⟨row75,CriticalRayCertificate.DegreeTwentyTwo.valid75⟩ else none) else (if id=76 then some ⟨row76,CriticalRayCertificate.DegreeTwentyTwo.valid76⟩ else none)))) else (if id<79 then (if id<78 then (if id=77 then some ⟨row77,CriticalRayCertificate.DegreeTwentyTwo.valid77⟩ else none) else (if id=78 then some ⟨row78,CriticalRayCertificate.DegreeTwentyTwo.valid78⟩ else none)) else (if id<80 then (if id=79 then some ⟨row79,CriticalRayCertificate.DegreeTwentyTwo.valid79⟩ else none) else (if id<81 then (if id=80 then some ⟨row80,CriticalRayCertificate.DegreeTwentyTwo.valid80⟩ else none) else (if id=81 then some ⟨row81,CriticalRayCertificate.DegreeTwentyTwo.valid81⟩ else none)))))) else (if id<100 then (if id<91 then (if id<85 then (if id<83 then (if id=82 then some ⟨row82,CriticalRayCertificate.DegreeTwentyTwo.valid82⟩ else none) else (if id=83 then some ⟨row83,CriticalRayCertificate.DegreeTwentyTwo.valid83⟩ else none)) else (if id<87 then (if id=85 then some ⟨row85,CriticalRayCertificate.DegreeTwentyTwo.valid85⟩ else none) else (if id<89 then (if id=87 then some ⟨row87,CriticalRayCertificate.DegreeTwentyTwo.valid87⟩ else none) else (if id=89 then some ⟨row89,CriticalRayCertificate.DegreeTwentyTwo.valid89⟩ else none)))) else (if id<94 then (if id<92 then (if id=91 then some ⟨row91,CriticalRayCertificate.DegreeTwentyTwo.valid91⟩ else none) else (if id=92 then some ⟨row92,CriticalRayCertificate.DegreeTwentyTwo.valid92⟩ else none)) else (if id<96 then (if id=94 then some ⟨row94,CriticalRayCertificate.DegreeTwentyTwo.valid94⟩ else none) else (if id<98 then (if id=96 then some ⟨row96,CriticalRayCertificate.DegreeTwentyTwo.valid96⟩ else none) else (if id=98 then some ⟨row98,CriticalRayCertificate.DegreeTwentyTwo.valid98⟩ else none))))) else (if id<108 then (if id<104 then (if id<102 then (if id=100 then some ⟨row100,CriticalRayCertificate.DegreeTwentyTwo.valid100⟩ else none) else (if id=102 then some ⟨row102,CriticalRayCertificate.DegreeTwentyTwo.valid102⟩ else none)) else (if id<105 then (if id=104 then some ⟨row104,CriticalRayCertificate.DegreeTwentyTwo.valid104⟩ else none) else (if id<106 then (if id=105 then some ⟨row105,CriticalRayCertificate.DegreeTwentyTwo.valid105⟩ else none) else (if id=106 then some ⟨row106,CriticalRayCertificate.DegreeTwentyTwo.valid106⟩ else none)))) else (if id<111 then (if id<110 then (if id=108 then some ⟨row108,CriticalRayCertificate.DegreeTwentyTwo.valid108⟩ else none) else (if id=110 then some ⟨row110,CriticalRayCertificate.DegreeTwentyTwo.valid110⟩ else none)) else (if id<112 then (if id=111 then some ⟨row111,CriticalRayCertificate.DegreeTwentyTwo.valid111⟩ else none) else (if id<113 then (if id=112 then some ⟨row112,CriticalRayCertificate.DegreeTwentyTwo.valid112⟩ else none) else (if id=113 then some ⟨row113,CriticalRayCertificate.DegreeTwentyTwo.valid113⟩ else none))))))) else (if id<141 then (if id<130 then (if id<121 then (if id<116 then (if id<115 then (if id=114 then some ⟨row114,CriticalRayCertificate.DegreeTwentyTwo.valid114⟩ else none) else (if id=115 then some ⟨row115,CriticalRayCertificate.DegreeTwentyTwo.valid115⟩ else none)) else (if id<119 then (if id=116 then some ⟨row116,CriticalRayCertificate.DegreeTwentyTwo.valid116⟩ else none) else (if id=119 then some ⟨row119,CriticalRayCertificate.DegreeTwentyTwo.valid119⟩ else none))) else (if id<125 then (if id<123 then (if id=121 then some ⟨row121,CriticalRayCertificate.DegreeTwentyTwo.valid121⟩ else none) else (if id=123 then some ⟨row123,CriticalRayCertificate.DegreeTwentyTwo.valid123⟩ else none)) else (if id<127 then (if id=125 then some ⟨row125,CriticalRayCertificate.DegreeTwentyTwo.valid125⟩ else none) else (if id<129 then (if id=127 then some ⟨row127,CriticalRayCertificate.DegreeTwentyTwo.valid127⟩ else none) else (if id=129 then some ⟨row129,CriticalRayCertificate.DegreeTwentyTwo.valid129⟩ else none))))) else (if id<135 then (if id<132 then (if id<131 then (if id=130 then some ⟨row130,CriticalRayCertificate.DegreeTwentyTwo.valid130⟩ else none) else (if id=131 then some ⟨row131,CriticalRayCertificate.DegreeTwentyTwo.valid131⟩ else none)) else (if id<133 then (if id=132 then some ⟨row132,CriticalRayCertificate.DegreeTwentyTwo.valid132⟩ else none) else (if id<134 then (if id=133 then some ⟨row133,CriticalRayCertificate.DegreeTwentyTwo.valid133⟩ else none) else (if id=134 then some ⟨row134,CriticalRayCertificate.DegreeTwentyTwo.valid134⟩ else none)))) else (if id<137 then (if id<136 then (if id=135 then some ⟨row135,CriticalRayCertificate.DegreeTwentyTwo.valid135⟩ else none) else (if id=136 then some ⟨row136,CriticalRayCertificate.DegreeTwentyTwo.valid136⟩ else none)) else (if id<139 then (if id=137 then some ⟨row137,CriticalRayCertificate.DegreeTwentyTwo.valid137⟩ else none) else (if id<140 then (if id=139 then some ⟨row139,CriticalRayCertificate.DegreeTwentyTwo.valid139⟩ else none) else (if id=140 then some ⟨row140,CriticalRayCertificate.DegreeTwentyTwo.valid140⟩ else none)))))) else (if id<159 then (if id<149 then (if id<144 then (if id<143 then (if id=141 then some ⟨row141,CriticalRayCertificate.DegreeTwentyTwo.valid141⟩ else none) else (if id=143 then some ⟨row143,CriticalRayCertificate.DegreeTwentyTwo.valid143⟩ else none)) else (if id<145 then (if id=144 then some ⟨row144,CriticalRayCertificate.DegreeTwentyTwo.valid144⟩ else none) else (if id<148 then (if id=145 then some ⟨row145,CriticalRayCertificate.DegreeTwentyTwo.valid145⟩ else none) else (if id=148 then some ⟨row148,CriticalRayCertificate.DegreeTwentyTwo.valid148⟩ else none)))) else (if id<152 then (if id<150 then (if id=149 then some ⟨row149,CriticalRayCertificate.DegreeTwentyTwo.valid149⟩ else none) else (if id=150 then some ⟨row150,CriticalRayCertificate.DegreeTwentyTwo.valid150⟩ else none)) else (if id<155 then (if id=152 then some ⟨row152,CriticalRayCertificate.DegreeTwentyTwo.valid152⟩ else none) else (if id<157 then (if id=155 then some ⟨row155,CriticalRayCertificate.DegreeTwentyTwo.valid155⟩ else none) else (if id=157 then some ⟨row157,CriticalRayCertificate.DegreeTwentyTwo.valid157⟩ else none))))) else (if id<172 then (if id<163 then (if id<161 then (if id=159 then some ⟨row159,CriticalRayCertificate.DegreeTwentyTwo.valid159⟩ else none) else (if id=161 then some ⟨row161,CriticalRayCertificate.DegreeTwentyTwo.valid161⟩ else none)) else (if id<166 then (if id=163 then some ⟨row163,CriticalRayCertificate.DegreeTwentyTwo.valid163⟩ else none) else (if id<169 then (if id=166 then some ⟨row166,CriticalRayCertificate.DegreeTwentyTwo.valid166⟩ else none) else (if id=169 then some ⟨row169,CriticalRayCertificate.DegreeTwentyTwo.valid169⟩ else none)))) else (if id<174 then (if id<173 then (if id=172 then some ⟨row172,CriticalRayCertificate.DegreeTwentyTwo.valid172⟩ else none) else (if id=173 then some ⟨row173,CriticalRayCertificate.DegreeTwentyTwo.valid173⟩ else none)) else (if id<175 then (if id=174 then some ⟨row174,CriticalRayCertificate.DegreeTwentyTwo.valid174⟩ else none) else (if id<176 then (if id=175 then some ⟨row175,CriticalRayCertificate.DegreeTwentyTwo.valid175⟩ else none) else (if id=176 then some ⟨row176,CriticalRayCertificate.DegreeTwentyTwo.valid176⟩ else none)))))))) else (if id<243 then (if id<213 then (if id<192 then (if id<182 then (if id<179 then (if id<178 then (if id=177 then some ⟨row177,CriticalRayCertificate.DegreeTwentyTwo.valid177⟩ else none) else (if id=178 then some ⟨row178,CriticalRayCertificate.DegreeTwentyTwo.valid178⟩ else none)) else (if id<180 then (if id=179 then some ⟨row179,CriticalRayCertificate.DegreeTwentyTwo.valid179⟩ else none) else (if id=180 then some ⟨row180,CriticalRayCertificate.DegreeTwentyTwo.valid180⟩ else none))) else (if id<185 then (if id<183 then (if id=182 then some ⟨row182,CriticalRayCertificate.DegreeTwentyTwo.valid182⟩ else none) else (if id=183 then some ⟨row183,CriticalRayCertificate.DegreeTwentyTwo.valid183⟩ else none)) else (if id<188 then (if id=185 then some ⟨row185,CriticalRayCertificate.DegreeTwentyTwo.valid185⟩ else none) else (if id<191 then (if id=188 then some ⟨row188,CriticalRayCertificate.DegreeTwentyTwo.valid188⟩ else none) else (if id=191 then some ⟨row191,CriticalRayCertificate.DegreeTwentyTwo.valid191⟩ else none))))) else (if id<208 then (if id<196 then (if id<195 then (if id=192 then some ⟨row192,CriticalRayCertificate.DegreeTwentyTwo.valid192⟩ else none) else (if id=195 then some ⟨row195,CriticalRayCertificate.DegreeTwentyTwo.valid195⟩ else none)) else (if id<199 then (if id=196 then some ⟨row196,CriticalRayCertificate.DegreeTwentyTwo.valid196⟩ else none) else (if id<206 then (if id=199 then some ⟨row199,CriticalRayCertificate.DegreeTwentyTwo.valid199⟩ else none) else (if id=206 then some ⟨row206,CriticalRayCertificate.DegreeTwentyTwo.valid206⟩ else none)))) else (if id<210 then (if id<209 then (if id=208 then some ⟨row208,CriticalRayCertificate.DegreeTwentyTwo.valid208⟩ else none) else (if id=209 then some ⟨row209,CriticalRayCertificate.DegreeTwentyTwo.valid209⟩ else none)) else (if id<211 then (if id=210 then some ⟨row210,CriticalRayCertificate.DegreeTwentyTwo.valid210⟩ else none) else (if id<212 then (if id=211 then some ⟨row211,CriticalRayCertificate.DegreeTwentyTwo.valid211⟩ else none) else (if id=212 then some ⟨row212,CriticalRayCertificate.DegreeTwentyTwo.valid212⟩ else none)))))) else (if id<223 then (if id<218 then (if id<215 then (if id<214 then (if id=213 then some ⟨row213,CriticalRayCertificate.DegreeTwentyTwo.valid213⟩ else none) else (if id=214 then some ⟨row214,CriticalRayCertificate.DegreeTwentyTwo.valid214⟩ else none)) else (if id<216 then (if id=215 then some ⟨row215,CriticalRayCertificate.DegreeTwentyTwo.valid215⟩ else none) else (if id<217 then (if id=216 then some ⟨row216,CriticalRayCertificate.DegreeTwentyTwo.valid216⟩ else none) else (if id=217 then some ⟨row217,CriticalRayCertificate.DegreeTwentyTwo.valid217⟩ else none)))) else (if id<220 then (if id<219 then (if id=218 then some ⟨row218,CriticalRayCertificate.DegreeTwentyTwo.valid218⟩ else none) else (if id=219 then some ⟨row219,CriticalRayCertificate.DegreeTwentyTwo.valid219⟩ else none)) else (if id<221 then (if id=220 then some ⟨row220,CriticalRayCertificate.DegreeTwentyTwo.valid220⟩ else none) else (if id<222 then (if id=221 then some ⟨row221,CriticalRayCertificate.DegreeTwentyTwo.valid221⟩ else none) else (if id=222 then some ⟨row222,CriticalRayCertificate.DegreeTwentyTwo.valid222⟩ else none))))) else (if id<234 then (if id<231 then (if id<225 then (if id=223 then some ⟨row223,CriticalRayCertificate.DegreeTwentyTwo.valid223⟩ else none) else (if id=225 then some ⟨row225,CriticalRayCertificate.DegreeTwentyTwo.valid225⟩ else none)) else (if id<232 then (if id=231 then some ⟨row231,CriticalRayCertificate.DegreeTwentyTwo.valid231⟩ else none) else (if id<233 then (if id=232 then some ⟨row232,CriticalRayCertificate.DegreeTwentyTwo.valid232⟩ else none) else (if id=233 then some ⟨row233,CriticalRayCertificate.DegreeTwentyTwo.valid233⟩ else none)))) else (if id<236 then (if id<235 then (if id=234 then some ⟨row234,CriticalRayCertificate.DegreeTwentyTwo.valid234⟩ else none) else (if id=235 then some ⟨row235,CriticalRayCertificate.DegreeTwentyTwo.valid235⟩ else none)) else (if id<241 then (if id=236 then some ⟨row236,CriticalRayCertificate.DegreeTwentyTwo.valid236⟩ else none) else (if id<242 then (if id=241 then some ⟨row241,CriticalRayCertificate.DegreeTwentyTwo.valid241⟩ else none) else (if id=242 then some ⟨row242,CriticalRayCertificate.DegreeTwentyTwo.valid242⟩ else none))))))) else (if id<323 then (if id<266 then (if id<258 then (if id<246 then (if id<245 then (if id=243 then some ⟨row243,CriticalRayCertificate.DegreeTwentyTwo.valid243⟩ else none) else (if id=245 then some ⟨row245,CriticalRayCertificate.DegreeTwentyTwo.valid245⟩ else none)) else (if id<253 then (if id=246 then some ⟨row246,CriticalRayCertificate.DegreeTwentyTwo.valid246⟩ else none) else (if id<256 then (if id=253 then some ⟨row253,CriticalRayCertificate.DegreeTwentyTwo.valid253⟩ else none) else (if id=256 then some ⟨row256,CriticalRayCertificate.DegreeTwentyTwo.valid256⟩ else none)))) else (if id<262 then (if id<260 then (if id=258 then some ⟨row258,CriticalRayCertificate.DegreeTwentyTwo.valid258⟩ else none) else (if id=260 then some ⟨row260,CriticalRayCertificate.DegreeTwentyTwo.valid260⟩ else none)) else (if id<264 then (if id=262 then some ⟨row262,CriticalRayCertificate.DegreeTwentyTwo.valid262⟩ else none) else (if id<265 then (if id=264 then some ⟨row264,CriticalRayCertificate.DegreeTwentyTwo.valid264⟩ else none) else (if id=265 then some ⟨row265,CriticalRayCertificate.DegreeTwentyTwo.valid265⟩ else none))))) else (if id<305 then (if id<297 then (if id<294 then (if id=266 then some ⟨row266,CriticalRayCertificate.DegreeTwentyTwo.valid266⟩ else none) else (if id=294 then some ⟨row294,CriticalRayCertificate.DegreeTwentyTwo.valid294⟩ else none)) else (if id<300 then (if id=297 then some ⟨row297,CriticalRayCertificate.DegreeTwentyTwo.valid297⟩ else none) else (if id<303 then (if id=300 then some ⟨row300,CriticalRayCertificate.DegreeTwentyTwo.valid300⟩ else none) else (if id=303 then some ⟨row303,CriticalRayCertificate.DegreeTwentyTwo.valid303⟩ else none)))) else (if id<308 then (if id<306 then (if id=305 then some ⟨row305,CriticalRayCertificate.DegreeTwentyTwo.valid305⟩ else none) else (if id=306 then some ⟨row306,CriticalRayCertificate.DegreeTwentyTwo.valid306⟩ else none)) else (if id<311 then (if id=308 then some ⟨row308,CriticalRayCertificate.DegreeTwentyTwo.valid308⟩ else none) else (if id<314 then (if id=311 then some ⟨row311,CriticalRayCertificate.DegreeTwentyTwo.valid311⟩ else none) else (if id=314 then some ⟨row314,CriticalRayCertificate.DegreeTwentyTwo.valid314⟩ else none)))))) else (if id<361 then (if id<340 then (if id<329 then (if id<326 then (if id=323 then some ⟨row323,CriticalRayCertificate.DegreeTwentyTwo.valid323⟩ else none) else (if id=326 then some ⟨row326,CriticalRayCertificate.DegreeTwentyTwo.valid326⟩ else none)) else (if id<332 then (if id=329 then some ⟨row329,CriticalRayCertificate.DegreeTwentyTwo.valid329⟩ else none) else (if id<333 then (if id=332 then some ⟨row332,CriticalRayCertificate.DegreeTwentyTwo.valid332⟩ else none) else (if id=333 then some ⟨row333,CriticalRayCertificate.DegreeTwentyTwo.valid333⟩ else none)))) else (if id<346 then (if id<343 then (if id=340 then some ⟨row340,CriticalRayCertificate.DegreeTwentyTwo.valid340⟩ else none) else (if id=343 then some ⟨row343,CriticalRayCertificate.DegreeTwentyTwo.valid343⟩ else none)) else (if id<349 then (if id=346 then some ⟨row346,CriticalRayCertificate.DegreeTwentyTwo.valid346⟩ else none) else (if id<358 then (if id=349 then some ⟨row349,CriticalRayCertificate.DegreeTwentyTwo.valid349⟩ else none) else (if id=358 then some ⟨row358,CriticalRayCertificate.DegreeTwentyTwo.valid358⟩ else none))))) else (if id<377 then (if id<367 then (if id<364 then (if id=361 then some ⟨row361,CriticalRayCertificate.DegreeTwentyTwo.valid361⟩ else none) else (if id=364 then some ⟨row364,CriticalRayCertificate.DegreeTwentyTwo.valid364⟩ else none)) else (if id<371 then (if id=367 then some ⟨row367,CriticalRayCertificate.DegreeTwentyTwo.valid367⟩ else none) else (if id<374 then (if id=371 then some ⟨row371,CriticalRayCertificate.DegreeTwentyTwo.valid371⟩ else none) else (if id=374 then some ⟨row374,CriticalRayCertificate.DegreeTwentyTwo.valid374⟩ else none)))) else (if id<383 then (if id<380 then (if id=377 then some ⟨row377,CriticalRayCertificate.DegreeTwentyTwo.valid377⟩ else none) else (if id=380 then some ⟨row380,CriticalRayCertificate.DegreeTwentyTwo.valid380⟩ else none)) else (if id<386 then (if id=383 then some ⟨row383,CriticalRayCertificate.DegreeTwentyTwo.valid383⟩ else none) else (if id<389 then (if id=386 then some ⟨row386,CriticalRayCertificate.DegreeTwentyTwo.valid386⟩ else none) else (if id=389 then some ⟨row389,CriticalRayCertificate.DegreeTwentyTwo.valid389⟩ else none))))))))) else (if id<548 then (if id<454 then (if id<419 then (if id<409 then (if id<402 then (if id<396 then (if id<393 then (if id=392 then some ⟨row392,CriticalRayCertificate.DegreeTwentyTwo.valid392⟩ else none) else (if id=393 then some ⟨row393,CriticalRayCertificate.DegreeTwentyTwo.valid393⟩ else none)) else (if id<399 then (if id=396 then some ⟨row396,CriticalRayCertificate.DegreeTwentyTwo.valid396⟩ else none) else (if id=399 then some ⟨row399,CriticalRayCertificate.DegreeTwentyTwo.valid399⟩ else none))) else (if id<406 then (if id<405 then (if id=402 then some ⟨row402,CriticalRayCertificate.DegreeTwentyTwo.valid402⟩ else none) else (if id=405 then some ⟨row405,CriticalRayCertificate.DegreeTwentyTwo.valid405⟩ else none)) else (if id<407 then (if id=406 then some ⟨row406,CriticalRayCertificate.DegreeTwentyTwo.valid406⟩ else none) else (if id<408 then (if id=407 then some ⟨row407,CriticalRayCertificate.DegreeTwentyTwo.valid407⟩ else none) else (if id=408 then some ⟨row408,CriticalRayCertificate.DegreeTwentyTwo.valid408⟩ else none))))) else (if id<414 then (if id<411 then (if id<410 then (if id=409 then some ⟨row409,CriticalRayCertificate.DegreeTwentyTwo.valid409⟩ else none) else (if id=410 then some ⟨row410,CriticalRayCertificate.DegreeTwentyTwo.valid410⟩ else none)) else (if id<412 then (if id=411 then some ⟨row411,CriticalRayCertificate.DegreeTwentyTwo.valid411⟩ else none) else (if id<413 then (if id=412 then some ⟨row412,CriticalRayCertificate.DegreeTwentyTwo.valid412⟩ else none) else (if id=413 then some ⟨row413,CriticalRayCertificate.DegreeTwentyTwo.valid413⟩ else none)))) else (if id<416 then (if id<415 then (if id=414 then some ⟨row414,CriticalRayCertificate.DegreeTwentyTwo.valid414⟩ else none) else (if id=415 then some ⟨row415,CriticalRayCertificate.DegreeTwentyTwo.valid415⟩ else none)) else (if id<417 then (if id=416 then some ⟨row416,CriticalRayCertificate.DegreeTwentyTwo.valid416⟩ else none) else (if id<418 then (if id=417 then some ⟨row417,CriticalRayCertificate.DegreeTwentyTwo.valid417⟩ else none) else (if id=418 then some ⟨row418,CriticalRayCertificate.DegreeTwentyTwo.valid418⟩ else none)))))) else (if id<441 then (if id<430 then (if id<421 then (if id<420 then (if id=419 then some ⟨row419,CriticalRayCertificate.DegreeTwentyTwo.valid419⟩ else none) else (if id=420 then some ⟨row420,CriticalRayCertificate.DegreeTwentyTwo.valid420⟩ else none)) else (if id<424 then (if id=421 then some ⟨row421,CriticalRayCertificate.DegreeTwentyTwo.valid421⟩ else none) else (if id<428 then (if id=424 then some ⟨row424,CriticalRayCertificate.DegreeTwentyTwo.valid424⟩ else none) else (if id=428 then some ⟨row428,CriticalRayCertificate.DegreeTwentyTwo.valid428⟩ else none)))) else (if id<433 then (if id<432 then (if id=430 then some ⟨row430,CriticalRayCertificate.DegreeTwentyTwo.valid430⟩ else none) else (if id=432 then some ⟨row432,CriticalRayCertificate.DegreeTwentyTwo.valid432⟩ else none)) else (if id<435 then (if id=433 then some ⟨row433,CriticalRayCertificate.DegreeTwentyTwo.valid433⟩ else none) else (if id<436 then (if id=435 then some ⟨row435,CriticalRayCertificate.DegreeTwentyTwo.valid435⟩ else none) else (if id=436 then some ⟨row436,CriticalRayCertificate.DegreeTwentyTwo.valid436⟩ else none))))) else (if id<446 then (if id<443 then (if id<442 then (if id=441 then some ⟨row441,CriticalRayCertificate.DegreeTwentyTwo.valid441⟩ else none) else (if id=442 then some ⟨row442,CriticalRayCertificate.DegreeTwentyTwo.valid442⟩ else none)) else (if id<444 then (if id=443 then some ⟨row443,CriticalRayCertificate.DegreeTwentyTwo.valid443⟩ else none) else (if id<445 then (if id=444 then some ⟨row444,CriticalRayCertificate.DegreeTwentyTwo.valid444⟩ else none) else (if id=445 then some ⟨row445,CriticalRayCertificate.DegreeTwentyTwo.valid445⟩ else none)))) else (if id<448 then (if id<447 then (if id=446 then some ⟨row446,CriticalRayCertificate.DegreeTwentyTwo.valid446⟩ else none) else (if id=447 then some ⟨row447,CriticalRayCertificate.DegreeTwentyTwo.valid447⟩ else none)) else (if id<452 then (if id=448 then some ⟨row448,CriticalRayCertificate.DegreeTwentyTwo.valid448⟩ else none) else (if id<453 then (if id=452 then some ⟨row452,CriticalRayCertificate.DegreeTwentyTwo.valid452⟩ else none) else (if id=453 then some ⟨row453,CriticalRayCertificate.DegreeTwentyTwo.valid453⟩ else none))))))) else (if id<524 then (if id<500 then (if id<485 then (if id<476 then (if id<455 then (if id=454 then some ⟨row454,CriticalRayCertificate.DegreeTwentyTwo.valid454⟩ else none) else (if id=455 then some ⟨row455,CriticalRayCertificate.DegreeTwentyTwo.valid455⟩ else none)) else (if id<479 then (if id=476 then some ⟨row476,CriticalRayCertificate.DegreeTwentyTwo.valid476⟩ else none) else (if id<482 then (if id=479 then some ⟨row479,CriticalRayCertificate.DegreeTwentyTwo.valid479⟩ else none) else (if id=482 then some ⟨row482,CriticalRayCertificate.DegreeTwentyTwo.valid482⟩ else none)))) else (if id<491 then (if id<488 then (if id=485 then some ⟨row485,CriticalRayCertificate.DegreeTwentyTwo.valid485⟩ else none) else (if id=488 then some ⟨row488,CriticalRayCertificate.DegreeTwentyTwo.valid488⟩ else none)) else (if id<494 then (if id=491 then some ⟨row491,CriticalRayCertificate.DegreeTwentyTwo.valid491⟩ else none) else (if id<497 then (if id=494 then some ⟨row494,CriticalRayCertificate.DegreeTwentyTwo.valid494⟩ else none) else (if id=497 then some ⟨row497,CriticalRayCertificate.DegreeTwentyTwo.valid497⟩ else none))))) else (if id<515 then (if id<506 then (if id<503 then (if id=500 then some ⟨row500,CriticalRayCertificate.DegreeTwentyTwo.valid500⟩ else none) else (if id=503 then some ⟨row503,CriticalRayCertificate.DegreeTwentyTwo.valid503⟩ else none)) else (if id<509 then (if id=506 then some ⟨row506,CriticalRayCertificate.DegreeTwentyTwo.valid506⟩ else none) else (if id<512 then (if id=509 then some ⟨row509,CriticalRayCertificate.DegreeTwentyTwo.valid509⟩ else none) else (if id=512 then some ⟨row512,CriticalRayCertificate.DegreeTwentyTwo.valid512⟩ else none)))) else (if id<521 then (if id<518 then (if id=515 then some ⟨row515,CriticalRayCertificate.DegreeTwentyTwo.valid515⟩ else none) else (if id=518 then some ⟨row518,CriticalRayCertificate.DegreeTwentyTwo.valid518⟩ else none)) else (if id<522 then (if id=521 then some ⟨row521,CriticalRayCertificate.DegreeTwentyTwo.valid521⟩ else none) else (if id<523 then (if id=522 then some ⟨row522,CriticalRayCertificate.DegreeTwentyTwo.valid522⟩ else none) else (if id=523 then some ⟨row523,CriticalRayCertificate.DegreeTwentyTwo.valid523⟩ else none)))))) else (if id<538 then (if id<533 then (if id<530 then (if id<525 then (if id=524 then some ⟨row524,CriticalRayCertificate.DegreeTwentyTwo.valid524⟩ else none) else (if id=525 then some ⟨row525,CriticalRayCertificate.DegreeTwentyTwo.valid525⟩ else none)) else (if id<531 then (if id=530 then some ⟨row530,CriticalRayCertificate.DegreeTwentyTwo.valid530⟩ else none) else (if id<532 then (if id=531 then some ⟨row531,CriticalRayCertificate.DegreeTwentyTwo.valid531⟩ else none) else (if id=532 then some ⟨row532,CriticalRayCertificate.DegreeTwentyTwo.valid532⟩ else none)))) else (if id<535 then (if id<534 then (if id=533 then some ⟨row533,CriticalRayCertificate.DegreeTwentyTwo.valid533⟩ else none) else (if id=534 then some ⟨row534,CriticalRayCertificate.DegreeTwentyTwo.valid534⟩ else none)) else (if id<536 then (if id=535 then some ⟨row535,CriticalRayCertificate.DegreeTwentyTwo.valid535⟩ else none) else (if id<537 then (if id=536 then some ⟨row536,CriticalRayCertificate.DegreeTwentyTwo.valid536⟩ else none) else (if id=537 then some ⟨row537,CriticalRayCertificate.DegreeTwentyTwo.valid537⟩ else none))))) else (if id<543 then (if id<540 then (if id<539 then (if id=538 then some ⟨row538,CriticalRayCertificate.DegreeTwentyTwo.valid538⟩ else none) else (if id=539 then some ⟨row539,CriticalRayCertificate.DegreeTwentyTwo.valid539⟩ else none)) else (if id<541 then (if id=540 then some ⟨row540,CriticalRayCertificate.DegreeTwentyTwo.valid540⟩ else none) else (if id<542 then (if id=541 then some ⟨row541,CriticalRayCertificate.DegreeTwentyTwo.valid541⟩ else none) else (if id=542 then some ⟨row542,CriticalRayCertificate.DegreeTwentyTwo.valid542⟩ else none)))) else (if id<545 then (if id<544 then (if id=543 then some ⟨row543,CriticalRayCertificate.DegreeTwentyTwo.valid543⟩ else none) else (if id=544 then some ⟨row544,CriticalRayCertificate.DegreeTwentyTwo.valid544⟩ else none)) else (if id<546 then (if id=545 then some ⟨row545,CriticalRayCertificate.DegreeTwentyTwo.valid545⟩ else none) else (if id<547 then (if id=546 then some ⟨row546,CriticalRayCertificate.DegreeTwentyTwo.valid546⟩ else none) else (if id=547 then some ⟨row547,CriticalRayCertificate.DegreeTwentyTwo.valid547⟩ else none)))))))) else (if id<667 then (if id<616 then (if id<577 then (if id<564 then (if id<558 then (if id<550 then (if id=548 then some ⟨row548,CriticalRayCertificate.DegreeTwentyTwo.valid548⟩ else none) else (if id=550 then some ⟨row550,CriticalRayCertificate.DegreeTwentyTwo.valid550⟩ else none)) else (if id<561 then (if id=558 then some ⟨row558,CriticalRayCertificate.DegreeTwentyTwo.valid558⟩ else none) else (if id=561 then some ⟨row561,CriticalRayCertificate.DegreeTwentyTwo.valid561⟩ else none))) else (if id<568 then (if id<567 then (if id=564 then some ⟨row564,CriticalRayCertificate.DegreeTwentyTwo.valid564⟩ else none) else (if id=567 then some ⟨row567,CriticalRayCertificate.DegreeTwentyTwo.valid567⟩ else none)) else (if id<571 then (if id=568 then some ⟨row568,CriticalRayCertificate.DegreeTwentyTwo.valid568⟩ else none) else (if id<574 then (if id=571 then some ⟨row571,CriticalRayCertificate.DegreeTwentyTwo.valid571⟩ else none) else (if id=574 then some ⟨row574,CriticalRayCertificate.DegreeTwentyTwo.valid574⟩ else none))))) else (if id<594 then (if id<589 then (if id<586 then (if id=577 then some ⟨row577,CriticalRayCertificate.DegreeTwentyTwo.valid577⟩ else none) else (if id=586 then some ⟨row586,CriticalRayCertificate.DegreeTwentyTwo.valid586⟩ else none)) else (if id<592 then (if id=589 then some ⟨row589,CriticalRayCertificate.DegreeTwentyTwo.valid589⟩ else none) else (if id<593 then (if id=592 then some ⟨row592,CriticalRayCertificate.DegreeTwentyTwo.valid592⟩ else none) else (if id=593 then some ⟨row593,CriticalRayCertificate.DegreeTwentyTwo.valid593⟩ else none)))) else (if id<599 then (if id<595 then (if id=594 then some ⟨row594,CriticalRayCertificate.DegreeTwentyTwo.valid594⟩ else none) else (if id=595 then some ⟨row595,CriticalRayCertificate.DegreeTwentyTwo.valid595⟩ else none)) else (if id<603 then (if id=599 then some ⟨row599,CriticalRayCertificate.DegreeTwentyTwo.valid599⟩ else none) else (if id<608 then (if id=603 then some ⟨row603,CriticalRayCertificate.DegreeTwentyTwo.valid603⟩ else none) else (if id=608 then some ⟨row608,CriticalRayCertificate.DegreeTwentyTwo.valid608⟩ else none)))))) else (if id<649 then (if id<636 then (if id<626 then (if id<622 then (if id=616 then some ⟨row616,CriticalRayCertificate.DegreeTwentyTwo.valid616⟩ else none) else (if id=622 then some ⟨row622,CriticalRayCertificate.DegreeTwentyTwo.valid622⟩ else none)) else (if id<631 then (if id=626 then some ⟨row626,CriticalRayCertificate.DegreeTwentyTwo.valid626⟩ else none) else (if id<635 then (if id=631 then some ⟨row631,CriticalRayCertificate.DegreeTwentyTwo.valid631⟩ else none) else (if id=635 then some ⟨row635,CriticalRayCertificate.DegreeTwentyTwo.valid635⟩ else none)))) else (if id<644 then (if id<640 then (if id=636 then some ⟨row636,CriticalRayCertificate.DegreeTwentyTwo.valid636⟩ else none) else (if id=640 then some ⟨row640,CriticalRayCertificate.DegreeTwentyTwo.valid640⟩ else none)) else (if id<645 then (if id=644 then some ⟨row644,CriticalRayCertificate.DegreeTwentyTwo.valid644⟩ else none) else (if id<648 then (if id=645 then some ⟨row645,CriticalRayCertificate.DegreeTwentyTwo.valid645⟩ else none) else (if id=648 then some ⟨row648,CriticalRayCertificate.DegreeTwentyTwo.valid648⟩ else none))))) else (if id<656 then (if id<653 then (if id<652 then (if id=649 then some ⟨row649,CriticalRayCertificate.DegreeTwentyTwo.valid649⟩ else none) else (if id=652 then some ⟨row652,CriticalRayCertificate.DegreeTwentyTwo.valid652⟩ else none)) else (if id<654 then (if id=653 then some ⟨row653,CriticalRayCertificate.DegreeTwentyTwo.valid653⟩ else none) else (if id<655 then (if id=654 then some ⟨row654,CriticalRayCertificate.DegreeTwentyTwo.valid654⟩ else none) else (if id=655 then some ⟨row655,CriticalRayCertificate.DegreeTwentyTwo.valid655⟩ else none)))) else (if id<660 then (if id<657 then (if id=656 then some ⟨row656,CriticalRayCertificate.DegreeTwentyTwo.valid656⟩ else none) else (if id=657 then some ⟨row657,CriticalRayCertificate.DegreeTwentyTwo.valid657⟩ else none)) else (if id<664 then (if id=660 then some ⟨row660,CriticalRayCertificate.DegreeTwentyTwo.valid660⟩ else none) else (if id<666 then (if id=664 then some ⟨row664,CriticalRayCertificate.DegreeTwentyTwo.valid664⟩ else none) else (if id=666 then some ⟨row666,CriticalRayCertificate.DegreeTwentyTwo.valid666⟩ else none))))))) else (if id<700 then (if id<688 then (if id<678 then (if id<669 then (if id<668 then (if id=667 then some ⟨row667,CriticalRayCertificate.DegreeTwentyTwo.valid667⟩ else none) else (if id=668 then some ⟨row668,CriticalRayCertificate.DegreeTwentyTwo.valid668⟩ else none)) else (if id<672 then (if id=669 then some ⟨row669,CriticalRayCertificate.DegreeTwentyTwo.valid669⟩ else none) else (if id<675 then (if id=672 then some ⟨row672,CriticalRayCertificate.DegreeTwentyTwo.valid672⟩ else none) else (if id=675 then some ⟨row675,CriticalRayCertificate.DegreeTwentyTwo.valid675⟩ else none)))) else (if id<681 then (if id<679 then (if id=678 then some ⟨row678,CriticalRayCertificate.DegreeTwentyTwo.valid678⟩ else none) else (if id=679 then some ⟨row679,CriticalRayCertificate.DegreeTwentyTwo.valid679⟩ else none)) else (if id<684 then (if id=681 then some ⟨row681,CriticalRayCertificate.DegreeTwentyTwo.valid681⟩ else none) else (if id<687 then (if id=684 then some ⟨row684,CriticalRayCertificate.DegreeTwentyTwo.valid684⟩ else none) else (if id=687 then some ⟨row687,CriticalRayCertificate.DegreeTwentyTwo.valid687⟩ else none))))) else (if id<693 then (if id<690 then (if id<689 then (if id=688 then some ⟨row688,CriticalRayCertificate.DegreeTwentyTwo.valid688⟩ else none) else (if id=689 then some ⟨row689,CriticalRayCertificate.DegreeTwentyTwo.valid689⟩ else none)) else (if id<691 then (if id=690 then some ⟨row690,CriticalRayCertificate.DegreeTwentyTwo.valid690⟩ else none) else (if id<692 then (if id=691 then some ⟨row691,CriticalRayCertificate.DegreeTwentyTwo.valid691⟩ else none) else (if id=692 then some ⟨row692,CriticalRayCertificate.DegreeTwentyTwo.valid692⟩ else none)))) else (if id<695 then (if id<694 then (if id=693 then some ⟨row693,CriticalRayCertificate.DegreeTwentyTwo.valid693⟩ else none) else (if id=694 then some ⟨row694,CriticalRayCertificate.DegreeTwentyTwo.valid694⟩ else none)) else (if id<696 then (if id=695 then some ⟨row695,CriticalRayCertificate.DegreeTwentyTwo.valid695⟩ else none) else (if id<697 then (if id=696 then some ⟨row696,CriticalRayCertificate.DegreeTwentyTwo.valid696⟩ else none) else (if id=697 then some ⟨row697,CriticalRayCertificate.DegreeTwentyTwo.valid697⟩ else none)))))) else (if id<724 then (if id<717 then (if id<708 then (if id<704 then (if id=700 then some ⟨row700,CriticalRayCertificate.DegreeTwentyTwo.valid700⟩ else none) else (if id=704 then some ⟨row704,CriticalRayCertificate.DegreeTwentyTwo.valid704⟩ else none)) else (if id<712 then (if id=708 then some ⟨row708,CriticalRayCertificate.DegreeTwentyTwo.valid708⟩ else none) else (if id<716 then (if id=712 then some ⟨row712,CriticalRayCertificate.DegreeTwentyTwo.valid712⟩ else none) else (if id=716 then some ⟨row716,CriticalRayCertificate.DegreeTwentyTwo.valid716⟩ else none)))) else (if id<719 then (if id<718 then (if id=717 then some ⟨row717,CriticalRayCertificate.DegreeTwentyTwo.valid717⟩ else none) else (if id=718 then some ⟨row718,CriticalRayCertificate.DegreeTwentyTwo.valid718⟩ else none)) else (if id<720 then (if id=719 then some ⟨row719,CriticalRayCertificate.DegreeTwentyTwo.valid719⟩ else none) else (if id<722 then (if id=720 then some ⟨row720,CriticalRayCertificate.DegreeTwentyTwo.valid720⟩ else none) else (if id=722 then some ⟨row722,CriticalRayCertificate.DegreeTwentyTwo.valid722⟩ else none))))) else (if id<744 then (if id<731 then (if id<729 then (if id=724 then some ⟨row724,CriticalRayCertificate.DegreeTwentyTwo.valid724⟩ else none) else (if id=729 then some ⟨row729,CriticalRayCertificate.DegreeTwentyTwo.valid729⟩ else none)) else (if id<734 then (if id=731 then some ⟨row731,CriticalRayCertificate.DegreeTwentyTwo.valid731⟩ else none) else (if id<737 then (if id=734 then some ⟨row734,CriticalRayCertificate.DegreeTwentyTwo.valid734⟩ else none) else (if id=737 then some ⟨row737,CriticalRayCertificate.DegreeTwentyTwo.valid737⟩ else none)))) else (if id<746 then (if id<745 then (if id=744 then some ⟨row744,CriticalRayCertificate.DegreeTwentyTwo.valid744⟩ else none) else (if id=745 then some ⟨row745,CriticalRayCertificate.DegreeTwentyTwo.valid745⟩ else none)) else (if id<750 then (if id=746 then some ⟨row746,CriticalRayCertificate.DegreeTwentyTwo.valid746⟩ else none) else (if id<757 then (if id=750 then some ⟨row750,CriticalRayCertificate.DegreeTwentyTwo.valid750⟩ else none) else (if id=757 then some ⟨row757,CriticalRayCertificate.DegreeTwentyTwo.valid757⟩ else none))))))))))

end Borcea.LowDegreeCover.SmallIndex22
