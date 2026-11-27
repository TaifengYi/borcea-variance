import Borcea.EndpointMiddleScaled1500Prices

namespace Borcea.ScaledDrift.FifteenHundred
open Borcea.ScaledDrift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def box1 : Box := ⟨(387/1000), (641/1000), (383/10), (201/1000)⟩
theorem price1 : AdjInterior (1/5) (2/5) box1 := by decide +kernel

def box2 : Box := ⟨(641/1000), (447/500), (383/10), (281/1000)⟩
theorem price2 : AdjInterior (1/5) (3/10) box2 := by decide +kernel

def box3 : Box := ⟨(641/1000), (447/500), (381/10), (51/250)⟩
theorem price3 : AdjInterior (3/10) (2/5) box3 := by decide +kernel

def box4 : Box := ⟨(641/1000), (447/500), (381/10), (141/500)⟩

def box5 : Box := ⟨(641/1000), (447/500), (381/10), (141/500)⟩

def box6 : Box := ⟨(387/1000), (257/500), (188/5), (12/125)⟩
theorem price6 : AdjInterior (2/5) (7/10) box6 := by decide +kernel

def box7 : Box := ⟨(257/500), (641/1000), (373/10), (121/1000)⟩
theorem price7 : AdjInterior (2/5) (7/10) box7 := by decide +kernel

def box8 : Box := ⟨(387/1000), (257/500), (69/2), (73/1000)⟩
theorem price8 : AdjInterior (7/10) 1 box8 := by decide +kernel

def box9 : Box := ⟨(257/500), (641/1000), 34, (23/250)⟩
theorem price9 : AdjInterior (7/10) 1 box9 := by decide +kernel

def box10 : Box := ⟨(387/1000), (641/1000), 34, (23/250)⟩

def box11 : Box := ⟨(641/1000), (447/500), (369/10), (17/100)⟩
theorem price11 : AdjInterior (2/5) (7/10) box11 := by decide +kernel

def box12 : Box := ⟨(641/1000), (447/500), (166/5), (131/1000)⟩
theorem price12 : AdjInterior (7/10) 1 box12 := by decide +kernel

def box13 : Box := ⟨(387/1000), (447/500), (166/5), (189/1000)⟩

def box14 : Box := ⟨(387/1000), (447/500), (166/5), (189/1000)⟩

def box15 : Box := ⟨(387/1000), (447/500), (166/5), (189/1000)⟩

def box16 : Box := ⟨(447/500), (1021/1000), (191/5), (321/1000)⟩
theorem price16 : AdjInterior (1/5) (3/10) box16 := by decide +kernel

def box17 : Box := ⟨(1021/1000), (1147/1000), (191/5), (361/1000)⟩
theorem price17 : AdjInterior (1/5) (3/10) box17 := by decide +kernel

def box18 : Box := ⟨(1147/1000), (1273/1000), (383/10), (399/1000)⟩
theorem price18 : AdjInterior (1/5) (1/4) box18 := by decide +kernel

def box19 : Box := ⟨(1147/1000), (1273/1000), (381/10), (67/200)⟩
theorem price19 : AdjInterior (1/4) (3/10) box19 := by decide +kernel

def box20 : Box := ⟨(1273/1000), (7/5), (383/10), (23/100)⟩
theorem price20 : AdjInterior (1/5) (9/40) box20 := by decide +kernel

def box21 : Box := ⟨(1273/1000), (7/5), (383/10), (1/4)⟩
theorem price21 : AdjInterior (1/5) (9/40) box21 := by decide +kernel

def box22 : Box := ⟨(1273/1000), (7/5), (383/10), (3/8)⟩
theorem price22 : AdjInterior (1/5) (9/40) box22 := by decide +kernel

def box23 : Box := ⟨(1273/1000), (7/5), (383/10), (2/5)⟩
theorem price23 : AdjInterior (1/5) (9/40) box23 := by decide +kernel

def box24 : Box := ⟨(1273/1000), (261/200), (383/10), (403/1000)⟩
theorem price24 : DirectInterior box24 := by decide +kernel

def box25 : Box := ⟨(1273/1000), (261/200), (383/10), (199/500)⟩

def box26 : Box := ⟨(261/200), (1337/1000), (383/10), (81/200)⟩
theorem price26 : DirectInterior box26 := by decide +kernel

def box27 : Box := ⟨(1273/1000), (1337/1000), (383/10), (199/500)⟩

def box28 : Box := ⟨(1337/1000), (7/5), (383/10), (409/1000)⟩
theorem price28 : DirectInterior box28 := by decide +kernel

def box29 : Box := ⟨(1273/1000), (7/5), (383/10), (409/1000)⟩

def box30 : Box := ⟨(1273/1000), (7/5), (383/10), (409/1000)⟩

def box31 : Box := ⟨(1273/1000), (7/5), (383/10), (409/1000)⟩

def box32 : Box := ⟨(1273/1000), (7/5), (191/5), (2/5)⟩
theorem price32 : AdjInterior (9/40) (1/4) box32 := by decide +kernel

def box33 : Box := ⟨(1273/1000), (7/5), (191/5), (417/1000)⟩

def box34 : Box := ⟨(1273/1000), (7/5), (381/10), (46/125)⟩
theorem price34 : AdjInterior (1/4) (3/10) box34 := by decide +kernel

def box35 : Box := ⟨(447/500), (1147/1000), (188/5), (53/200)⟩
theorem price35 : AdjInterior (3/10) (1/2) box35 := by decide +kernel

def box36 : Box := ⟨(1147/1000), (7/5), (187/5), (13/40)⟩
theorem price36 : DirectInterior box36 := by decide +kernel

def box37 : Box := ⟨(447/500), (1147/1000), (163/5), (53/250)⟩
theorem price37 : AdjInterior (1/2) 1 box37 := by decide +kernel

def box38 : Box := ⟨(1147/1000), (7/5), 32, (263/1000)⟩
theorem price38 : DirectInterior box38 := by decide +kernel

def box39 : Box := ⟨(447/500), (7/5), 32, (263/1000)⟩

def box40 : Box := ⟨(447/500), (7/5), 32, (263/1000)⟩

def box41 : Box := ⟨(387/1000), (451/1000), (166/5), (11/200)⟩
theorem price41 : AdjInterior 1 (6/5) box41 := by decide +kernel

def box42 : Box := ⟨(451/1000), (257/500), (303/10), (17/250)⟩
theorem price42 : AdjInterior 1 (6/5) box42 := by decide +kernel

def box43 : Box := ⟨(257/500), (641/1000), 30, (43/500)⟩
theorem price43 : AdjInterior 1 (6/5) box43 := by decide +kernel

def box44 : Box := ⟨(387/1000), (451/1000), (166/5), (1/20)⟩
theorem price44 : AdjInterior (6/5) (7/5) box44 := by decide +kernel

def box45 : Box := ⟨(451/1000), (257/500), (301/10), (63/1000)⟩
theorem price45 : AdjInterior (6/5) (7/5) box45 := by decide +kernel

def box46 : Box := ⟨(257/500), (641/1000), (148/5), (2/25)⟩
theorem price46 : AdjInterior (6/5) (7/5) box46 := by decide +kernel

def box47 : Box := ⟨(387/1000), (641/1000), (131/5), (49/500)⟩

def box48 : Box := ⟨(641/1000), (447/500), (147/5), (61/500)⟩
theorem price48 : AdjInterior 1 (6/5) box48 := by decide +kernel

def box49 : Box := ⟨(641/1000), (447/500), (142/5), (29/250)⟩
theorem price49 : AdjInterior (6/5) (7/5) box49 := by decide +kernel

def box50 : Box := ⟨(387/1000), (447/500), (129/5), (139/1000)⟩

def box51 : Box := ⟨(387/1000), (447/500), (129/5), (139/1000)⟩

def box52 : Box := ⟨(387/1000), (447/500), (129/5), (139/1000)⟩

def box53 : Box := ⟨(447/500), (1147/1000), (127/5), (181/1000)⟩
theorem price53 : DirectInterior box53 := by decide +kernel

def box54 : Box := ⟨(1147/1000), (7/5), 25, (9/40)⟩
theorem price54 : DirectInterior box54 := by decide +kernel

def box55 : Box := ⟨(447/500), (7/5), 25, (9/40)⟩

def box56 : Box := ⟨(447/500), (7/5), 25, (9/40)⟩

def box57 : Box := ⟨(447/500), (7/5), 25, (9/40)⟩

def box58 : Box := ⟨(387/1000), (451/1000), (166/5), (47/1000)⟩
theorem price58 : AdjInterior (7/5) (9/4) box58 := by decide +kernel

def box59 : Box := ⟨(451/1000), (257/500), (291/10), (61/1000)⟩
theorem price59 : AdjInterior (7/5) (9/4) box59 := by decide +kernel

def box60 : Box := ⟨(257/500), (641/1000), (289/10), (77/1000)⟩
theorem price60 : AdjInterior (7/5) (403/250) box60 := by decide +kernel

def box61 : Box := ⟨(257/500), (289/500), (277/10), (17/250)⟩
theorem price61 : AdjInterior (403/250) (73/40) box61 := by decide +kernel

def box62 : Box := ⟨(289/500), (641/1000), (138/5), (19/250)⟩
theorem price62 : AdjInterior (403/250) (73/40) box62 := by decide +kernel

def box63 : Box := ⟨(257/500), (273/500), (137/5), (31/500)⟩
theorem price63 : AdjInterior (73/40) (9/4) box63 := by decide +kernel

def box64 : Box := ⟨(273/500), (281/500), (133/5), (33/500)⟩
theorem price64 : AdjInterior (73/40) (9/4) box64 := by decide +kernel

def box65 : Box := ⟨(281/500), (289/500), (259/10), (7/100)⟩
theorem price65 : AdjInterior (73/40) (9/4) box65 := by decide +kernel

def box66 : Box := ⟨(289/500), (641/1000), (53/2), (3/40)⟩
theorem price66 : AdjInterior (73/40) 2 box66 := by decide +kernel

def box67 : Box := ⟨(289/500), (117/200), (128/5), (69/1000)⟩
theorem price67 : AdjInterior 2 (9/4) box67 := by decide +kernel

def box68 : Box := ⟨(117/200), (593/1000), (259/10), (69/1000)⟩
theorem price68 : AdjInterior 2 (17/8) box68 := by decide +kernel

def box69 : Box := ⟨(117/200), (593/1000), (128/5), (69/1000)⟩
theorem price69 : AdjInterior (17/8) (547/250) box69 := by decide +kernel

def box70 : Box := ⟨(117/200), (593/1000), (126/5), (69/1000)⟩
theorem price70 : AdjInterior (547/250) (9/4) box70 := by decide +kernel

def box71 : Box := ⟨(593/1000), (609/1000), (259/10), (71/1000)⟩
theorem price71 : AdjInterior 2 (17/8) box71 := by decide +kernel

def box72 : Box := ⟨(593/1000), (609/1000), (126/5), (9/125)⟩
theorem price72 : AdjInterior (17/8) (9/4) box72 := by decide +kernel

def box73 : Box := ⟨(609/1000), (641/1000), (259/10), (3/40)⟩
theorem price73 : AdjInterior 2 (17/8) box73 := by decide +kernel

def box74 : Box := ⟨(609/1000), (641/1000), (126/5), (3/40)⟩
theorem price74 : AdjInterior (17/8) (9/4) box74 := by decide +kernel

def box75 : Box := ⟨(387/1000), (641/1000), (119/5), (93/1000)⟩

def box76 : Box := ⟨(641/1000), (96/125), (133/5), (99/1000)⟩
theorem price76 : AdjInterior (7/5) (73/40) box76 := by decide +kernel

def box77 : Box := ⟨(96/125), (447/500), (263/10), (117/1000)⟩
theorem price77 : AdjInterior (7/5) (73/40) box77 := by decide +kernel

def box78 : Box := ⟨(641/1000), (141/200), (131/5), (21/250)⟩
theorem price78 : AdjInterior (73/40) (1019/500) box78 := by decide +kernel

def box79 : Box := ⟨(641/1000), (141/200), (251/10), (21/250)⟩
theorem price79 : AdjInterior (1019/500) (9/4) box79 := by decide +kernel

def box80 : Box := ⟨(141/200), (96/125), (247/10), (97/1000)⟩
theorem price80 : AdjInterior (73/40) (9/4) box80 := by decide +kernel

def box81 : Box := ⟨(96/125), (447/500), (123/5), (113/1000)⟩
theorem price81 : DirectInterior box81 := by decide +kernel

def box82 : Box := ⟨(641/1000), (447/500), (123/5), (113/1000)⟩

def box83 : Box := ⟨(387/1000), (447/500), (231/10), (133/1000)⟩

def box84 : Box := ⟨(387/1000), (447/500), (231/10), (133/1000)⟩

def box85 : Box := ⟨(387/1000), (447/500), (231/10), (133/1000)⟩

def box86 : Box := ⟨(447/500), (1147/1000), (112/5), (22/125)⟩
theorem price86 : DirectInterior box86 := by decide +kernel

def box87 : Box := ⟨(1147/1000), (7/5), (217/10), (111/500)⟩
theorem price87 : DirectInterior box87 := by decide +kernel

def box88 : Box := ⟨(7/5), (17/10), (379/10), (23/100)⟩
theorem price88 : DirectInterior box88 := by decide +kernel

def box89 : Box := ⟨(7/5), (17/10), (379/10), (1/4)⟩
theorem price89 : DirectInterior box89 := by decide +kernel

def box90 : Box := ⟨(7/5), (31/20), 38, (217/500)⟩
theorem price90 : DirectInterior box90 := by decide +kernel

def box91 : Box := ⟨(31/20), (17/10), (379/10), (217/500)⟩
theorem price91 : DirectInterior box91 := by decide +kernel

def box92 : Box := ⟨(7/5), (17/10), (379/10), (217/500)⟩

def box93 : Box := ⟨(7/5), (17/10), (188/5), (49/125)⟩
theorem price93 : DirectInterior box93 := by decide +kernel

def box94 : Box := ⟨(17/10), 2, (187/5), (467/1000)⟩
theorem price94 : DirectInterior box94 := by decide +kernel

def box95 : Box := ⟨(7/5), 2, (176/5), (199/500)⟩
theorem price95 : DirectInterior box95 := by decide +kernel

def box96 : Box := ⟨(7/5), 2, (154/5), (79/250)⟩
theorem price96 : DirectInterior box96 := by decide +kernel

def box97 : Box := ⟨(7/5), 2, (121/5), (331/1000)⟩
theorem price97 : DirectInterior box97 := by decide +kernel

def box98 : Box := ⟨(7/5), 2, (239/10), (287/1000)⟩
theorem price98 : DirectInterior box98 := by decide +kernel

def box99 : Box := ⟨(7/5), 2, (231/10), (27/100)⟩
theorem price99 : DirectInterior box99 := by decide +kernel

def box100 : Box := ⟨2, (49/20), (73/2), (501/1000)⟩
theorem price100 : DirectInterior box100 := by decide +kernel

def box101 : Box := ⟨2, (49/20), 34, (433/1000)⟩
theorem price101 : DirectInterior box101 := by decide +kernel

def box102 : Box := ⟨2, (49/20), (301/10), (19/50)⟩
theorem price102 : DirectInterior box102 := by decide +kernel

def box103 : Box := ⟨2, (49/20), (237/10), (207/500)⟩
theorem price103 : DirectInterior box103 := by decide +kernel

def box104 : Box := ⟨2, (49/20), (229/10), (367/1000)⟩
theorem price104 : DirectInterior box104 := by decide +kernel

def box105 : Box := ⟨2, (49/20), (113/5), (169/500)⟩
theorem price105 : DirectInterior box105 := by decide +kernel

def box106 : Box := ⟨(49/20), (29/10), (361/10), (501/1000)⟩
theorem price106 : DirectInterior box106 := by decide +kernel

def box107 : Box := ⟨(49/20), (29/10), (173/5), (503/1000)⟩
theorem price107 : DirectInterior box107 := by decide +kernel

def box108 : Box := ⟨(49/20), (29/10), (163/5), (113/250)⟩
theorem price108 : DirectInterior box108 := by decide +kernel

def box109 : Box := ⟨(49/20), (29/10), (139/5), (47/100)⟩
theorem price109 : DirectInterior box109 := by decide +kernel

def box110 : Box := ⟨(49/20), (107/40), (47/2), (87/200)⟩
theorem price110 : DirectInterior box110 := by decide +kernel

def box111 : Box := ⟨(107/40), (29/10), (116/5), (239/500)⟩
theorem price111 : DirectInterior box111 := by decide +kernel

def box112 : Box := ⟨(49/20), (29/10), (241/10), (413/1000)⟩
theorem price112 : DirectInterior box112 := by decide +kernel

def box113 : Box := ⟨(49/20), (29/10), (122/5), (387/1000)⟩
theorem price113 : DirectInterior box113 := by decide +kernel

def box114 : Box := ⟨(49/20), (29/10), 22, (411/1000)⟩
theorem price114 : DirectInterior box114 := by decide +kernel

def box115 : Box := ⟨(29/10), (27/8), (347/10), (267/500)⟩
theorem price115 : DirectInterior box115 := by decide +kernel

def box116 : Box := ⟨(29/10), (27/8), (67/2), (269/500)⟩
theorem price116 : DirectInterior box116 := by decide +kernel

def box117 : Box := ⟨(29/10), (27/8), 32, (513/1000)⟩
theorem price117 : DirectInterior box117 := by decide +kernel

def box118 : Box := ⟨(29/10), (27/8), (144/5), (66/125)⟩
theorem price118 : DirectInterior box118 := by decide +kernel

def box119 : Box := ⟨(29/10), (1569/500), (259/10), (97/200)⟩
theorem price119 : DirectInterior box119 := by decide +kernel

def box120 : Box := ⟨(29/10), (1569/500), (243/10), (237/500)⟩
theorem price120 : DirectInterior box120 := by decide +kernel

def box121 : Box := ⟨(29/10), (1569/500), (241/10), (461/1000)⟩
theorem price121 : DirectInterior box121 := by decide +kernel

def box122 : Box := ⟨(1569/500), (27/8), (128/5), (66/125)⟩
theorem price122 : DirectInterior box122 := by decide +kernel

def box123 : Box := ⟨(1569/500), (27/8), (241/10), (257/500)⟩
theorem price123 : DirectInterior box123 := by decide +kernel

def box124 : Box := ⟨(1569/500), (27/8), (118/5), (507/1000)⟩
theorem price124 : DirectInterior box124 := by decide +kernel

def box125 : Box := ⟨(29/10), (27/8), (49/2), (473/1000)⟩
theorem price125 : DirectInterior box125 := by decide +kernel

def box126 : Box := ⟨(29/10), (27/8), (124/5), (227/500)⟩
theorem price126 : DirectInterior box126 := by decide +kernel

def box127 : Box := ⟨(29/10), (27/8), (237/10), (463/1000)⟩
theorem price127 : DirectInterior box127 := by decide +kernel

def box128 : Box := ⟨(29/10), (27/8), (231/10), (91/200)⟩
theorem price128 : DirectInterior box128 := by decide +kernel

def box129 : Box := ⟨(29/10), (27/8), (45/2), (449/1000)⟩
theorem price129 : DirectInterior box129 := by decide +kernel

def box130 : Box := ⟨(27/8), (3613/1000), (57/2), (23/100)⟩
theorem price130 : DirectInterior box130 := by decide +kernel

def box131 : Box := ⟨(27/8), (3613/1000), (57/2), (1/4)⟩
theorem price131 : DirectInterior box131 := by decide +kernel

def box132 : Box := ⟨(27/8), (3613/1000), (186/5), (217/500)⟩
theorem price132 : DirectInterior box132 := by decide +kernel

def box133 : Box := ⟨(27/8), (3613/1000), (339/10), (551/1000)⟩
theorem price133 : DirectInterior box133 := by decide +kernel

def box134 : Box := ⟨(27/8), (3613/1000), (157/5), (117/200)⟩
theorem price134 : DirectInterior box134 := by decide +kernel

def box135 : Box := ⟨(27/8), (3613/1000), (57/2), (561/1000)⟩
theorem price135 : DirectInterior box135 := by decide +kernel

def box136 : Box := ⟨(3613/1000), (77/20), (141/5), (23/100)⟩
theorem price136 : DirectInterior box136 := by decide +kernel

def box137 : Box := ⟨(3613/1000), (77/20), (141/5), (1/4)⟩
theorem price137 : DirectInterior box137 := by decide +kernel

def box138 : Box := ⟨(3613/1000), (77/20), (371/10), (217/500)⟩
theorem price138 : DirectInterior box138 := by decide +kernel

def box139 : Box := ⟨(3613/1000), (77/20), (141/5), (2/5)⟩
theorem price139 : DirectInterior box139 := by decide +kernel

def box140 : Box := ⟨(3613/1000), (77/20), (182/5), (467/1000)⟩
theorem price140 : DirectInterior box140 := by decide +kernel

def box141 : Box := ⟨(3613/1000), (77/20), (177/5), (501/1000)⟩
theorem price141 : DirectInterior box141 := by decide +kernel

def box142 : Box := ⟨(3613/1000), (77/20), (161/5), (73/125)⟩
theorem price142 : DirectInterior box142 := by decide +kernel

def box143 : Box := ⟨(3613/1000), (77/20), (156/5), (72/125)⟩
theorem price143 : DirectInterior box143 := by decide +kernel

def box144 : Box := ⟨(3613/1000), (77/20), (303/10), (567/1000)⟩
theorem price144 : DirectInterior box144 := by decide +kernel

def box145 : Box := ⟨(3613/1000), (77/20), (146/5), (283/500)⟩
theorem price145 : DirectInterior box145 := by decide +kernel

def box146 : Box := ⟨(3613/1000), (77/20), (141/5), (113/200)⟩
theorem price146 : DirectInterior box146 := by decide +kernel

def box147 : Box := ⟨(3613/1000), (77/20), (141/5), (667/1000)⟩

def box148 : Box := ⟨(27/8), (3613/1000), (269/10), (269/500)⟩
theorem price148 : DirectInterior box148 := by decide +kernel

def box149 : Box := ⟨(27/8), (1747/500), (127/5), (263/500)⟩
theorem price149 : DirectInterior box149 := by decide +kernel

def box150 : Box := ⟨(1747/500), (3613/1000), (253/10), (273/500)⟩
theorem price150 : DirectInterior box150 := by decide +kernel

def box151 : Box := ⟨(27/8), (1747/500), (247/10), (519/1000)⟩
theorem price151 : DirectInterior box151 := by decide +kernel

def box152 : Box := ⟨(27/8), (1747/500), 24, (21/40)⟩
theorem price152 : DirectInterior box152 := by decide +kernel

def box153 : Box := ⟨(1747/500), (3613/1000), (123/5), (539/1000)⟩
theorem price153 : DirectInterior box153 := by decide +kernel

def box154 : Box := ⟨(1747/500), (1777/500), (239/10), (67/125)⟩
theorem price154 : DirectInterior box154 := by decide +kernel

def box155 : Box := ⟨(1777/500), (3613/1000), (239/10), (23/100)⟩
theorem price155 : DirectInterior box155 := by decide +kernel

def box156 : Box := ⟨(1777/500), (3613/1000), (239/10), (1/4)⟩
theorem price156 : DirectInterior box156 := by decide +kernel

def box157 : Box := ⟨(1777/500), (3613/1000), (239/10), (2/5)⟩
theorem price157 : DirectInterior box157 := by decide +kernel

def box158 : Box := ⟨(1777/500), (3613/1000), (121/5), (269/500)⟩
theorem price158 : DirectInterior box158 := by decide +kernel

def box159 : Box := ⟨(1777/500), (3613/1000), (239/10), (27/50)⟩
theorem price159 : DirectInterior box159 := by decide +kernel

def box160 : Box := ⟨(1777/500), (3613/1000), (239/10), (109/200)⟩

def box161 : Box := ⟨(27/8), (1747/500), (241/10), (257/500)⟩
theorem price161 : DirectInterior box161 := by decide +kernel

def box162 : Box := ⟨(1747/500), (3613/1000), (121/5), (529/1000)⟩
theorem price162 : DirectInterior box162 := by decide +kernel

def box163 : Box := ⟨(1747/500), (3613/1000), (49/2), (259/500)⟩
theorem price163 : DirectInterior box163 := by decide +kernel

def box164 : Box := ⟨(27/8), (3613/1000), (122/5), (129/250)⟩
theorem price164 : DirectInterior box164 := by decide +kernel

def box165 : Box := ⟨(3613/1000), (933/250), (134/5), (279/500)⟩
theorem price165 : DirectInterior box165 := by decide +kernel

def box166 : Box := ⟨(3613/1000), (933/250), 26, (549/1000)⟩
theorem price166 : DirectInterior box166 := by decide +kernel

def box167 : Box := ⟨(3613/1000), (933/250), (126/5), (277/500)⟩
theorem price167 : DirectInterior box167 := by decide +kernel

def box168 : Box := ⟨(933/250), (77/20), (133/5), (579/1000)⟩
theorem price168 : DirectInterior box168 := by decide +kernel

def box169 : Box := ⟨(933/250), (77/20), (251/10), (23/100)⟩
theorem price169 : DirectInterior box169 := by decide +kernel

def box170 : Box := ⟨(933/250), (77/20), (251/10), (1/4)⟩
theorem price170 : DirectInterior box170 := by decide +kernel

def box171 : Box := ⟨(933/250), (77/20), (251/10), (2/5)⟩
theorem price171 : DirectInterior box171 := by decide +kernel

def box172 : Box := ⟨(933/250), (3791/1000), (259/10), (559/1000)⟩
theorem price172 : DirectInterior box172 := by decide +kernel

def box173 : Box := ⟨(933/250), (3791/1000), (251/10), (113/200)⟩
theorem price173 : DirectInterior box173 := by decide +kernel

def box174 : Box := ⟨(3791/1000), (77/20), (129/5), (57/100)⟩
theorem price174 : DirectInterior box174 := by decide +kernel

def box175 : Box := ⟨(3791/1000), (77/20), (251/10), (287/500)⟩
theorem price175 : DirectInterior box175 := by decide +kernel

def box176 : Box := ⟨(933/250), (77/20), (251/10), (293/500)⟩

def box177 : Box := ⟨(3613/1000), (933/250), (119/5), (23/100)⟩
theorem price177 : DirectInterior box177 := by decide +kernel

def box178 : Box := ⟨(3613/1000), (933/250), (119/5), (1/4)⟩
theorem price178 : DirectInterior box178 := by decide +kernel

def box179 : Box := ⟨(3613/1000), (933/250), (119/5), (2/5)⟩
theorem price179 : DirectInterior box179 := by decide +kernel

def box180 : Box := ⟨(3613/1000), (3673/1000), (49/2), (11/20)⟩
theorem price180 : DirectInterior box180 := by decide +kernel

def box181 : Box := ⟨(3613/1000), (3673/1000), (119/5), (127/250)⟩
theorem price181 : DirectInterior box181 := by decide +kernel

def box182 : Box := ⟨(3613/1000), (3643/1000), (121/5), (271/500)⟩
theorem price182 : DirectInterior box182 := by decide +kernel

def box183 : Box := ⟨(3613/1000), (3643/1000), (119/5), (547/1000)⟩
theorem price183 : DirectInterior box183 := by decide +kernel

def box184 : Box := ⟨(3643/1000), (3673/1000), (121/5), (547/1000)⟩
theorem price184 : DirectInterior box184 := by decide +kernel

def box185 : Box := ⟨(3643/1000), (3673/1000), (119/5), (551/1000)⟩
theorem price185 : DirectInterior box185 := by decide +kernel

def box186 : Box := ⟨(3613/1000), (3673/1000), (119/5), (139/250)⟩

def box187 : Box := ⟨(3673/1000), (933/250), (49/2), (559/1000)⟩
theorem price187 : DirectInterior box187 := by decide +kernel

def box188 : Box := ⟨(3673/1000), (933/250), (119/5), (127/250)⟩
theorem price188 : DirectInterior box188 := by decide +kernel

def box189 : Box := ⟨(3673/1000), (3703/1000), (241/10), (277/500)⟩
theorem price189 : DirectInterior box189 := by decide +kernel

def box190 : Box := ⟨(3673/1000), (3703/1000), 24, (551/1000)⟩
theorem price190 : DirectInterior box190 := by decide +kernel

def box191 : Box := ⟨(3673/1000), (3703/1000), 24, (549/1000)⟩
theorem price191 : DirectInterior box191 := by decide +kernel

def box192 : Box := ⟨(3673/1000), (3703/1000), (119/5), (561/1000)⟩

def box193 : Box := ⟨(3703/1000), (933/250), (241/10), (279/500)⟩
theorem price193 : DirectInterior box193 := by decide +kernel

def box194 : Box := ⟨(3703/1000), (933/250), (239/10), (279/500)⟩
theorem price194 : DirectInterior box194 := by decide +kernel

def box195 : Box := ⟨(3703/1000), (933/250), 24, (553/1000)⟩
theorem price195 : DirectInterior box195 := by decide +kernel

def box196 : Box := ⟨(3703/1000), (933/250), (119/5), (14/25)⟩

def box197 : Box := ⟨(3613/1000), (933/250), (119/5), (23/40)⟩

def box198 : Box := ⟨(3613/1000), (3673/1000), (241/10), (27/50)⟩
theorem price198 : DirectInterior box198 := by decide +kernel

def box199 : Box := ⟨(3673/1000), (933/250), 24, (551/1000)⟩
theorem price199 : DirectInterior box199 := by decide +kernel

def box200 : Box := ⟨(3613/1000), (933/250), (243/10), (539/1000)⟩
theorem price200 : DirectInterior box200 := by decide +kernel

def box201 : Box := ⟨(3613/1000), (933/250), (121/5), (537/1000)⟩
theorem price201 : DirectInterior box201 := by decide +kernel

def box202 : Box := ⟨(933/250), (77/20), (237/10), (23/100)⟩
theorem price202 : DirectInterior box202 := by decide +kernel

def box203 : Box := ⟨(933/250), (77/20), (237/10), (1/4)⟩
theorem price203 : DirectInterior box203 := by decide +kernel

def box204 : Box := ⟨(933/250), (77/20), (237/10), (2/5)⟩
theorem price204 : DirectInterior box204 := by decide +kernel

def box205 : Box := ⟨(933/250), (3791/1000), (122/5), (127/250)⟩
theorem price205 : DirectInterior box205 := by decide +kernel

def box206 : Box := ⟨(933/250), (1881/500), (122/5), (283/500)⟩
theorem price206 : DirectInterior box206 := by decide +kernel

def box207 : Box := ⟨(1881/500), (3791/1000), (122/5), (57/100)⟩
theorem price207 : DirectInterior box207 := by decide +kernel

def box208 : Box := ⟨(933/250), (3791/1000), (237/10), (127/250)⟩
theorem price208 : DirectInterior box208 := by decide +kernel

def box209 : Box := ⟨(933/250), (1881/500), (241/10), (281/500)⟩
theorem price209 : DirectInterior box209 := by decide +kernel

def box210 : Box := ⟨(933/250), (1881/500), (239/10), (281/500)⟩
theorem price210 : DirectInterior box210 := by decide +kernel

def box211 : Box := ⟨(933/250), (1881/500), (239/10), (14/25)⟩
theorem price211 : DirectInterior box211 := by decide +kernel

def box212 : Box := ⟨(1881/500), (3791/1000), 24, (569/1000)⟩
theorem price212 : DirectInterior box212 := by decide +kernel

def box213 : Box := ⟨(1881/500), (3791/1000), (239/10), (567/1000)⟩
theorem price213 : DirectInterior box213 := by decide +kernel

def box214 : Box := ⟨(1881/500), (3791/1000), (119/5), (283/500)⟩
theorem price214 : DirectInterior box214 := by decide +kernel

def box215 : Box := ⟨(3791/1000), (77/20), (237/10), (127/250)⟩
theorem price215 : DirectInterior box215 := by decide +kernel

def box216 : Box := ⟨(3791/1000), (3821/1000), (122/5), (23/40)⟩
theorem price216 : DirectInterior box216 := by decide +kernel

def box217 : Box := ⟨(3821/1000), (77/20), (243/10), (581/1000)⟩
theorem price217 : DirectInterior box217 := by decide +kernel

def box218 : Box := ⟨(3791/1000), (1903/500), 24, (571/1000)⟩
theorem price218 : DirectInterior box218 := by decide +kernel

def box219 : Box := ⟨(1903/500), (3821/1000), 24, (287/500)⟩
theorem price219 : DirectInterior box219 := by decide +kernel

def box220 : Box := ⟨(3791/1000), (1903/500), (119/5), (571/1000)⟩
theorem price220 : DirectInterior box220 := by decide +kernel

def box221 : Box := ⟨(1903/500), (3821/1000), (119/5), (573/1000)⟩
theorem price221 : DirectInterior box221 := by decide +kernel

def box222 : Box := ⟨(3791/1000), (3821/1000), (119/5), (571/1000)⟩
theorem price222 : DirectInterior box222 := by decide +kernel

def box223 : Box := ⟨(3821/1000), (77/20), 24, (289/500)⟩
theorem price223 : DirectInterior box223 := by decide +kernel

def box224 : Box := ⟨(3821/1000), (959/250), (119/5), (72/125)⟩
theorem price224 : DirectInterior box224 := by decide +kernel

def box225 : Box := ⟨(3821/1000), (959/250), (119/5), (573/1000)⟩
theorem price225 : DirectInterior box225 := by decide +kernel

def box226 : Box := ⟨(959/250), (77/20), (237/10), (29/50)⟩
theorem price226 : DirectInterior box226 := by decide +kernel

def box227 : Box := ⟨(933/250), (77/20), (237/10), (149/250)⟩

def box228 : Box := ⟨(933/250), (77/20), (233/10), (23/100)⟩
theorem price228 : DirectInterior box228 := by decide +kernel

def box229 : Box := ⟨(933/250), (77/20), (233/10), (1/4)⟩
theorem price229 : DirectInterior box229 := by decide +kernel

def box230 : Box := ⟨(933/250), (77/20), (233/10), (2/5)⟩
theorem price230 : DirectInterior box230 := by decide +kernel

def box231 : Box := ⟨(933/250), (3791/1000), 24, (559/1000)⟩
theorem price231 : DirectInterior box231 := by decide +kernel

def box232 : Box := ⟨(933/250), (3791/1000), (121/5), (69/125)⟩
theorem price232 : DirectInterior box232 := by decide +kernel

def box233 : Box := ⟨(933/250), (3791/1000), (121/5), (11/20)⟩
theorem price233 : DirectInterior box233 := by decide +kernel

def box234 : Box := ⟨(3791/1000), (77/20), (237/10), (127/250)⟩
theorem price234 : DirectInterior box234 := by decide +kernel

def box235 : Box := ⟨(3791/1000), (3821/1000), (119/5), (569/1000)⟩
theorem price235 : DirectInterior box235 := by decide +kernel

def box236 : Box := ⟨(3821/1000), (77/20), (237/10), (23/40)⟩
theorem price236 : DirectInterior box236 := by decide +kernel

def box237 : Box := ⟨(3791/1000), (77/20), 24, (563/1000)⟩
theorem price237 : DirectInterior box237 := by decide +kernel

def box238 : Box := ⟨(933/250), (77/20), (233/10), (117/200)⟩

def box239 : Box := ⟨(933/250), (77/20), (243/10), (69/125)⟩
theorem price239 : DirectInterior box239 := by decide +kernel

def box240 : Box := ⟨(933/250), (77/20), (49/2), (543/1000)⟩
theorem price240 : DirectInterior box240 := by decide +kernel

def box241 : Box := ⟨(27/8), (3613/1000), (241/10), (103/200)⟩
theorem price241 : DirectInterior box241 := by decide +kernel

def box242 : Box := ⟨(27/8), (3613/1000), (122/5), (247/500)⟩
theorem price242 : DirectInterior box242 := by decide +kernel

def box243 : Box := ⟨(3613/1000), (933/250), (239/10), (67/125)⟩
theorem price243 : DirectInterior box243 := by decide +kernel

def box244 : Box := ⟨(933/250), (77/20), (243/10), (68/125)⟩
theorem price244 : DirectInterior box244 := by decide +kernel

def box245 : Box := ⟨(933/250), (77/20), (123/5), (529/1000)⟩
theorem price245 : DirectInterior box245 := by decide +kernel

def box246 : Box := ⟨(3613/1000), (77/20), (247/10), (13/25)⟩
theorem price246 : DirectInterior box246 := by decide +kernel

def box247 : Box := ⟨(3613/1000), (77/20), (247/10), (513/1000)⟩
theorem price247 : DirectInterior box247 := by decide +kernel

def box248 : Box := ⟨(27/8), (3613/1000), (117/5), (251/500)⟩
theorem price248 : DirectInterior box248 := by decide +kernel

def box249 : Box := ⟨(3613/1000), (77/20), (241/10), (13/25)⟩
theorem price249 : DirectInterior box249 := by decide +kernel

def box250 : Box := ⟨(3613/1000), (77/20), (239/10), (64/125)⟩
theorem price250 : DirectInterior box250 := by decide +kernel

def box251 : Box := ⟨(27/8), (3613/1000), (229/10), (491/1000)⟩
theorem price251 : DirectInterior box251 := by decide +kernel

def box252 : Box := ⟨(27/8), (3613/1000), (223/10), (97/200)⟩
theorem price252 : DirectInterior box252 := by decide +kernel

def box253 : Box := ⟨(3613/1000), (77/20), (237/10), (253/500)⟩
theorem price253 : DirectInterior box253 := by decide +kernel

def box254 : Box := ⟨(3613/1000), (77/20), (233/10), (101/200)⟩
theorem price254 : DirectInterior box254 := by decide +kernel

def box255 : Box := ⟨(3613/1000), (933/250), (111/5), (101/200)⟩
theorem price255 : DirectInterior box255 := by decide +kernel

def box256 : Box := ⟨(933/250), (77/20), (221/10), (523/1000)⟩
theorem price256 : DirectInterior box256 := by decide +kernel

def box257 : Box := ⟨(77/20), (173/40), (369/10), (217/500)⟩
theorem price257 : DirectInterior box257 := by decide +kernel

def box258 : Box := ⟨(77/20), (173/40), (361/10), (467/1000)⟩
theorem price258 : DirectInterior box258 := by decide +kernel

def box259 : Box := ⟨(77/20), (173/40), (219/10), (23/100)⟩
theorem price259 : DirectInterior box259 := by decide +kernel

def box260 : Box := ⟨(77/20), (173/40), (219/10), (1/4)⟩
theorem price260 : DirectInterior box260 := by decide +kernel

def box261 : Box := ⟨(77/20), (173/40), (351/10), (501/1000)⟩
theorem price261 : DirectInterior box261 := by decide +kernel

def box262 : Box := ⟨(77/20), (511/125), 28, (2/5)⟩
theorem price262 : DirectInterior box262 := by decide +kernel

def box263 : Box := ⟨(77/20), (3969/1000), (321/10), (73/125)⟩
theorem price263 : DirectInterior box263 := by decide +kernel

def box264 : Box := ⟨(77/20), (3969/1000), (301/10), (77/125)⟩
theorem price264 : DirectInterior box264 := by decide +kernel

def box265 : Box := ⟨(77/20), (3969/1000), (281/10), (303/500)⟩
theorem price265 : DirectInterior box265 := by decide +kernel

def box266 : Box := ⟨(3969/1000), (511/125), 32, (73/125)⟩
theorem price266 : DirectInterior box266 := by decide +kernel

def box267 : Box := ⟨(3969/1000), (511/125), 30, (313/500)⟩
theorem price267 : DirectInterior box267 := by decide +kernel

def box268 : Box := ⟨(3969/1000), (511/125), 28, (313/500)⟩
theorem price268 : DirectInterior box268 := by decide +kernel

def box269 : Box := ⟨(77/20), (511/125), 28, (667/1000)⟩

def box270 : Box := ⟨(77/20), (3969/1000), (53/2), (3/5)⟩
theorem price270 : DirectInterior box270 := by decide +kernel

def box271 : Box := ⟨(77/20), (3969/1000), 25, (2/5)⟩
theorem price271 : DirectInterior box271 := by decide +kernel

def box272 : Box := ⟨(77/20), (391/100), (129/5), (579/1000)⟩
theorem price272 : DirectInterior box272 := by decide +kernel

def box273 : Box := ⟨(77/20), (391/100), 25, (117/200)⟩
theorem price273 : DirectInterior box273 := by decide +kernel

def box274 : Box := ⟨(391/100), (3969/1000), (257/10), (59/100)⟩
theorem price274 : DirectInterior box274 := by decide +kernel

def box275 : Box := ⟨(391/100), (3969/1000), 25, (297/500)⟩
theorem price275 : DirectInterior box275 := by decide +kernel

def box276 : Box := ⟨(77/20), (3969/1000), 25, (607/1000)⟩

def box277 : Box := ⟨(3969/1000), (511/125), (132/5), (31/50)⟩
theorem price277 : DirectInterior box277 := by decide +kernel

def box278 : Box := ⟨(3969/1000), (511/125), (249/10), (2/5)⟩
theorem price278 : DirectInterior box278 := by decide +kernel

def box279 : Box := ⟨(3969/1000), (4029/1000), (249/10), (309/500)⟩
theorem price279 : DirectInterior box279 := by decide +kernel

def box280 : Box := ⟨(4029/1000), (511/125), (249/10), (627/1000)⟩
theorem price280 : DirectInterior box280 := by decide +kernel

def box281 : Box := ⟨(3969/1000), (511/125), (249/10), (627/1000)⟩

def box282 : Box := ⟨(77/20), (3969/1000), (111/5), (2/5)⟩
theorem price282 : DirectInterior box282 := by decide +kernel

def box283 : Box := ⟨(77/20), (97/25), (243/10), (293/500)⟩
theorem price283 : DirectInterior box283 := by decide +kernel

def box284 : Box := ⟨(97/25), (391/100), (243/10), (59/100)⟩
theorem price284 : DirectInterior box284 := by decide +kernel

def box285 : Box := ⟨(77/20), (97/25), 24, (583/1000)⟩
theorem price285 : DirectInterior box285 := by decide +kernel

def box286 : Box := ⟨(77/20), (97/25), (119/5), (291/500)⟩
theorem price286 : DirectInterior box286 := by decide +kernel

def box287 : Box := ⟨(77/20), (97/25), (237/10), (11/20)⟩
theorem price287 : DirectInterior box287 := by decide +kernel

def box288 : Box := ⟨(77/20), (773/200), (237/10), (29/50)⟩
theorem price288 : DirectInterior box288 := by decide +kernel

def box289 : Box := ⟨(773/200), (97/25), (237/10), (291/500)⟩
theorem price289 : DirectInterior box289 := by decide +kernel

def box290 : Box := ⟨(77/20), (97/25), (237/10), (291/500)⟩

def box291 : Box := ⟨(77/20), (97/25), (237/10), (291/500)⟩

def box292 : Box := ⟨(97/25), (391/100), (118/5), (11/20)⟩
theorem price292 : DirectInterior box292 := by decide +kernel

def box293 : Box := ⟨(97/25), (391/100), (239/10), (589/1000)⟩
theorem price293 : DirectInterior box293 := by decide +kernel

def box294 : Box := ⟨(97/25), (779/200), (119/5), (117/200)⟩
theorem price294 : DirectInterior box294 := by decide +kernel

def box295 : Box := ⟨(97/25), (779/200), (118/5), (587/1000)⟩
theorem price295 : DirectInterior box295 := by decide +kernel

def box296 : Box := ⟨(779/200), (391/100), (119/5), (587/1000)⟩
theorem price296 : DirectInterior box296 := by decide +kernel

def box297 : Box := ⟨(779/200), (391/100), (118/5), (589/1000)⟩
theorem price297 : DirectInterior box297 := by decide +kernel

def box298 : Box := ⟨(97/25), (391/100), (118/5), (597/1000)⟩

def box299 : Box := ⟨(391/100), (197/50), (243/10), (119/200)⟩
theorem price299 : DirectInterior box299 := by decide +kernel

def box300 : Box := ⟨(197/50), (3969/1000), (121/5), (301/500)⟩
theorem price300 : DirectInterior box300 := by decide +kernel

def box301 : Box := ⟨(391/100), (197/50), (118/5), (11/20)⟩
theorem price301 : DirectInterior box301 := by decide +kernel

def box302 : Box := ⟨(391/100), (197/50), (239/10), (297/500)⟩
theorem price302 : DirectInterior box302 := by decide +kernel

def box303 : Box := ⟨(391/100), (157/40), (118/5), (297/500)⟩
theorem price303 : DirectInterior box303 := by decide +kernel

def box304 : Box := ⟨(157/40), (197/50), (118/5), (149/250)⟩
theorem price304 : DirectInterior box304 := by decide +kernel

def box305 : Box := ⟨(391/100), (197/50), (118/5), (301/500)⟩

def box306 : Box := ⟨(197/50), (3969/1000), (47/2), (11/20)⟩
theorem price306 : DirectInterior box306 := by decide +kernel

def box307 : Box := ⟨(197/50), (3969/1000), (239/10), (299/500)⟩
theorem price307 : DirectInterior box307 := by decide +kernel

def box308 : Box := ⟨(197/50), (791/200), (47/2), (601/1000)⟩
theorem price308 : DirectInterior box308 := by decide +kernel

def box309 : Box := ⟨(791/200), (3969/1000), (47/2), (603/1000)⟩
theorem price309 : DirectInterior box309 := by decide +kernel

def box310 : Box := ⟨(197/50), (3969/1000), (47/2), (609/1000)⟩

def box311 : Box := ⟨(77/20), (97/25), (119/5), (577/1000)⟩
theorem price311 : DirectInterior box311 := by decide +kernel

def box312 : Box := ⟨(97/25), (391/100), (119/5), (291/500)⟩
theorem price312 : DirectInterior box312 := by decide +kernel

def box313 : Box := ⟨(77/20), (391/100), 24, (287/500)⟩
theorem price313 : DirectInterior box313 := by decide +kernel

def box314 : Box := ⟨(77/20), (391/100), (239/10), (23/40)⟩
theorem price314 : DirectInterior box314 := by decide +kernel

def box315 : Box := ⟨(391/100), (197/50), (237/10), (589/1000)⟩
theorem price315 : DirectInterior box315 := by decide +kernel

def box316 : Box := ⟨(197/50), (3969/1000), (237/10), (593/1000)⟩
theorem price316 : DirectInterior box316 := by decide +kernel

def box317 : Box := ⟨(391/100), (3969/1000), (239/10), (293/500)⟩
theorem price317 : DirectInterior box317 := by decide +kernel

def box318 : Box := ⟨(391/100), (3969/1000), (119/5), (293/500)⟩
theorem price318 : DirectInterior box318 := by decide +kernel

def box319 : Box := ⟨(77/20), (391/100), (119/5), (143/250)⟩
theorem price319 : DirectInterior box319 := by decide +kernel

def box320 : Box := ⟨(391/100), (3969/1000), (237/10), (73/125)⟩
theorem price320 : DirectInterior box320 := by decide +kernel

def box321 : Box := ⟨(77/20), (3969/1000), (111/5), (82/125)⟩

def box322 : Box := ⟨(3969/1000), (511/125), (221/10), (2/5)⟩
theorem price322 : DirectInterior box322 := by decide +kernel

def box323 : Box := ⟨(3969/1000), (4029/1000), (121/5), (611/1000)⟩
theorem price323 : DirectInterior box323 := by decide +kernel

def box324 : Box := ⟨(3969/1000), (4029/1000), (47/2), (11/20)⟩
theorem price324 : DirectInterior box324 := by decide +kernel

def box325 : Box := ⟨(3969/1000), (3999/1000), (119/5), (121/200)⟩
theorem price325 : DirectInterior box325 := by decide +kernel

def box326 : Box := ⟨(3969/1000), (3999/1000), (47/2), (76/125)⟩
theorem price326 : DirectInterior box326 := by decide +kernel

def box327 : Box := ⟨(3999/1000), (4029/1000), (47/2), (309/500)⟩
theorem price327 : DirectInterior box327 := by decide +kernel

def box328 : Box := ⟨(3969/1000), (4029/1000), (47/2), (309/500)⟩

def box329 : Box := ⟨(4029/1000), (511/125), (241/10), (311/500)⟩
theorem price329 : DirectInterior box329 := by decide +kernel

def box330 : Box := ⟨(4029/1000), (4059/1000), (47/2), (311/500)⟩
theorem price330 : DirectInterior box330 := by decide +kernel

def box331 : Box := ⟨(4059/1000), (511/125), (117/5), (629/1000)⟩
theorem price331 : DirectInterior box331 := by decide +kernel

def box332 : Box := ⟨(3969/1000), (3999/1000), (117/5), (121/200)⟩
theorem price332 : DirectInterior box332 := by decide +kernel

def box333 : Box := ⟨(3999/1000), (4029/1000), (233/10), (153/250)⟩
theorem price333 : DirectInterior box333 := by decide +kernel

def box334 : Box := ⟨(3969/1000), (4029/1000), (237/10), (597/1000)⟩
theorem price334 : DirectInterior box334 := by decide +kernel

def box335 : Box := ⟨(4029/1000), (511/125), (116/5), (78/125)⟩
theorem price335 : DirectInterior box335 := by decide +kernel

def box336 : Box := ⟨(4029/1000), (511/125), (118/5), (76/125)⟩
theorem price336 : DirectInterior box336 := by decide +kernel

def box337 : Box := ⟨(3969/1000), (4029/1000), (118/5), (119/200)⟩
theorem price337 : DirectInterior box337 := by decide +kernel

def box338 : Box := ⟨(4029/1000), (511/125), (47/2), (303/500)⟩
theorem price338 : DirectInterior box338 := by decide +kernel

def box339 : Box := ⟨(3969/1000), (511/125), (221/10), (679/1000)⟩

def box340 : Box := ⟨(511/125), (173/40), (219/10), (2/5)⟩
theorem price340 : DirectInterior box340 := by decide +kernel

def box341 : Box := ⟨(511/125), (4207/1000), (139/5), (667/1000)⟩
theorem price341 : DirectInterior box341 := by decide +kernel

def box342 : Box := ⟨(511/125), (4207/1000), (131/5), (643/1000)⟩
theorem price342 : DirectInterior box342 := by decide +kernel

def box343 : Box := ⟨(511/125), (4207/1000), (247/10), (651/1000)⟩
theorem price343 : DirectInterior box343 := by decide +kernel

def box344 : Box := ⟨(511/125), (4207/1000), (247/10), (341/500)⟩

def box345 : Box := ⟨(511/125), (1037/250), (117/5), (13/20)⟩
theorem price345 : DirectInterior box345 := by decide +kernel

def box346 : Box := ⟨(1037/250), (4207/1000), (233/10), (663/1000)⟩
theorem price346 : DirectInterior box346 := by decide +kernel

def box347 : Box := ⟨(511/125), (4207/1000), (233/10), (663/1000)⟩

def box348 : Box := ⟨(511/125), (1037/250), (231/10), (159/250)⟩
theorem price348 : DirectInterior box348 := by decide +kernel

def box349 : Box := ⟨(511/125), (1037/250), (47/2), (31/50)⟩
theorem price349 : DirectInterior box349 := by decide +kernel

def box350 : Box := ⟨(1037/250), (4207/1000), (113/5), (659/1000)⟩
theorem price350 : DirectInterior box350 := by decide +kernel

def box351 : Box := ⟨(511/125), (4207/1000), (233/10), (629/1000)⟩
theorem price351 : DirectInterior box351 := by decide +kernel

def box352 : Box := ⟨(511/125), (4207/1000), 22, (677/1000)⟩

def box353 : Box := ⟨(4207/1000), (173/40), (277/10), (667/1000)⟩
theorem price353 : DirectInterior box353 := by decide +kernel

def box354 : Box := ⟨(4207/1000), (173/40), (123/5), (88/125)⟩
theorem price354 : DirectInterior box354 := by decide +kernel

def box355 : Box := ⟨(4207/1000), (173/40), (116/5), (171/250)⟩
theorem price355 : DirectInterior box355 := by decide +kernel

def box356 : Box := ⟨(4207/1000), (173/40), (219/10), (699/1000)⟩
theorem price356 : DirectInterior box356 := by decide +kernel

def box357 : Box := ⟨(77/20), (3969/1000), (241/10), (113/200)⟩
theorem price357 : DirectInterior box357 := by decide +kernel

def box358 : Box := ⟨(77/20), (3969/1000), (122/5), (11/20)⟩
theorem price358 : DirectInterior box358 := by decide +kernel

def box359 : Box := ⟨(3969/1000), (511/125), (233/10), (23/100)⟩
theorem price359 : DirectInterior box359 := by decide +kernel

def box360 : Box := ⟨(3969/1000), (511/125), (233/10), (1/4)⟩
theorem price360 : DirectInterior box360 := by decide +kernel

def box361 : Box := ⟨(3969/1000), (511/125), (233/10), (2/5)⟩
theorem price361 : DirectInterior box361 := by decide +kernel

def box362 : Box := ⟨(3969/1000), (511/125), (239/10), (587/1000)⟩
theorem price362 : DirectInterior box362 := by decide +kernel

def box363 : Box := ⟨(3969/1000), (511/125), (121/5), (571/1000)⟩
theorem price363 : DirectInterior box363 := by decide +kernel

def box364 : Box := ⟨(3969/1000), (511/125), (233/10), (301/500)⟩

def box365 : Box := ⟨(77/20), (3969/1000), (239/10), (277/500)⟩
theorem price365 : DirectInterior box365 := by decide +kernel

def box366 : Box := ⟨(3969/1000), (511/125), (237/10), (23/40)⟩
theorem price366 : DirectInterior box366 := by decide +kernel

def box367 : Box := ⟨(77/20), (3969/1000), (239/10), (27/50)⟩
theorem price367 : DirectInterior box367 := by decide +kernel

def box368 : Box := ⟨(3969/1000), (511/125), (119/5), (559/1000)⟩
theorem price368 : DirectInterior box368 := by decide +kernel

def box369 : Box := ⟨(77/20), (511/125), (237/10), (137/250)⟩
theorem price369 : DirectInterior box369 := by decide +kernel

def box370 : Box := ⟨(511/125), (4207/1000), (231/10), (5/8)⟩
theorem price370 : DirectInterior box370 := by decide +kernel

def box371 : Box := ⟨(4207/1000), (173/40), (229/10), (81/125)⟩
theorem price371 : DirectInterior box371 := by decide +kernel

def box372 : Box := ⟨(511/125), (173/40), (117/5), (617/1000)⟩
theorem price372 : DirectInterior box372 := by decide +kernel

def box373 : Box := ⟨(511/125), (4207/1000), (113/5), (121/200)⟩
theorem price373 : DirectInterior box373 := by decide +kernel

def box374 : Box := ⟨(4207/1000), (173/40), (45/2), (5/8)⟩
theorem price374 : DirectInterior box374 := by decide +kernel

def box375 : Box := ⟨(77/20), (3969/1000), (227/10), (68/125)⟩
theorem price375 : DirectInterior box375 := by decide +kernel

def box376 : Box := ⟨(3969/1000), (511/125), (113/5), (563/1000)⟩
theorem price376 : DirectInterior box376 := by decide +kernel

def box377 : Box := ⟨(77/20), (3969/1000), 22, (271/500)⟩
theorem price377 : DirectInterior box377 := by decide +kernel

def box378 : Box := ⟨(3969/1000), (511/125), (219/10), (561/1000)⟩
theorem price378 : DirectInterior box378 := by decide +kernel

def box379 : Box := ⟨(511/125), (173/40), (223/10), (151/250)⟩
theorem price379 : DirectInterior box379 := by decide +kernel

def box380 : Box := ⟨(511/125), (173/40), (217/10), (299/500)⟩
theorem price380 : DirectInterior box380 := by decide +kernel

def box381 : Box := ⟨(173/40), (24/5), (367/10), (217/500)⟩
theorem price381 : DirectInterior box381 := by decide +kernel

def box382 : Box := ⟨(173/40), (24/5), (179/5), (467/1000)⟩
theorem price382 : DirectInterior box382 := by decide +kernel

def box383 : Box := ⟨(173/40), (24/5), (347/10), (501/1000)⟩
theorem price383 : DirectInterior box383 := by decide +kernel

def box384 : Box := ⟨(173/40), (4563/1000), (217/10), (801/1000)⟩
theorem price384 : DirectInterior box384 := by decide +kernel

def box385 : Box := ⟨(173/40), (4563/1000), (106/5), (369/500)⟩
theorem price385 : DirectInterior box385 := by decide +kernel

def box386 : Box := ⟨(173/40), (4563/1000), (111/5), (669/1000)⟩
theorem price386 : DirectInterior box386 := by decide +kernel

def box387 : Box := ⟨(4563/1000), (24/5), (35/2), (467/500)⟩
theorem price387 : DirectInterior box387 := by decide +kernel

def box388 : Box := ⟨(173/40), (4563/1000), (201/10), (707/1000)⟩
theorem price388 : DirectInterior box388 := by decide +kernel

def box389 : Box := ⟨(4563/1000), (24/5), (199/10), (751/1000)⟩
theorem price389 : DirectInterior box389 := by decide +kernel

end Borcea.ScaledDrift.FifteenHundred
