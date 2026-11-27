import Borcea.EndpointMiddleScaledAlternative

namespace Borcea.ScaledDrift.ThreeThousand
open Borcea.ScaledDrift

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def box1 : Box := ⟨(547/1000), (211/250), (273/5), (341/1000)⟩
theorem price1 : AdjOK (3/20) box1 := by decide +kernel

def box2 : Box := ⟨(211/250), (1141/1000), (109/2), (48/125)⟩
theorem price2 : AdjOK (3/20) box2 := by decide +kernel

def box3 : Box := ⟨(547/1000), (87/125), (109/2), (49/250)⟩
theorem price3 : AdjOK (1/5) box3 := by decide +kernel

def box4 : Box := ⟨(87/125), (77/100), (109/2), (217/1000)⟩
theorem price4 : AdjOK (1/5) box4 := by decide +kernel

def box5 : Box := ⟨(77/100), (807/1000), (109/2), (57/250)⟩
theorem price5 : DirectOK box5 := by decide +kernel

def box6 : Box := ⟨(807/1000), (211/250), (109/2), (119/500)⟩
theorem price6 : DirectOK box6 := by decide +kernel

def box7 : Box := ⟨(87/125), (211/250), (109/2), (119/500)⟩

def box8 : Box := ⟨(87/125), (211/250), (109/2), (119/500)⟩

def box9 : Box := ⟨(211/250), (459/500), (272/5), (259/1000)⟩
theorem price9 : DirectOK box9 := by decide +kernel

def box10 : Box := ⟨(459/500), (124/125), (272/5), (7/25)⟩
theorem price10 : DirectOK box10 := by decide +kernel

def box11 : Box := ⟨(124/125), (1141/1000), (272/5), (161/500)⟩
theorem price11 : DirectOK box11 := by decide +kernel

def box12 : Box := ⟨(211/250), (1141/1000), (272/5), (161/500)⟩

def box13 : Box := ⟨(211/250), (1141/1000), (272/5), (161/500)⟩

def box14 : Box := ⟨(1141/1000), (347/200), (543/10), (401/1000)⟩
theorem price14 : DirectOK box14 := by decide +kernel

def box15 : Box := ⟨(547/1000), (211/250), (543/10), (187/1000)⟩
theorem price15 : AdjOK (3/10) box15 := by decide +kernel

def box16 : Box := ⟨(211/250), (1141/1000), (271/5), (253/1000)⟩
theorem price16 : DirectOK box16 := by decide +kernel

def box17 : Box := ⟨(1141/1000), (347/200), 54, (193/500)⟩
theorem price17 : DirectOK box17 := by decide +kernel

def box18 : Box := ⟨(547/1000), (621/1000), (268/5), (101/1000)⟩
theorem price18 : DirectOK box18 := by decide +kernel

def box19 : Box := ⟨(621/1000), (87/125), (107/2), (113/1000)⟩
theorem price19 : DirectOK box19 := by decide +kernel

def box20 : Box := ⟨(547/1000), (87/125), (107/2), (113/1000)⟩

def box21 : Box := ⟨(547/1000), (87/125), (489/10), (73/1000)⟩
theorem price21 : DirectOK box21 := by decide +kernel

def box22 : Box := ⟨(87/125), (211/250), (483/10), (19/125)⟩
theorem price22 : DirectOK box22 := by decide +kernel

def box23 : Box := ⟨(547/1000), (211/250), (483/10), (19/125)⟩

def box24 : Box := ⟨(547/1000), (211/250), (483/10), (19/125)⟩

def box25 : Box := ⟨(547/1000), (211/250), (483/10), (19/125)⟩

def box26 : Box := ⟨(211/250), (1141/1000), (473/10), (21/100)⟩
theorem price26 : DirectOK box26 := by decide +kernel

def box27 : Box := ⟨(1141/1000), (347/200), (229/5), (329/1000)⟩
theorem price27 : DirectOK box27 := by decide +kernel

def box28 : Box := ⟨(547/1000), (87/125), (431/10), (13/200)⟩
theorem price28 : DirectOK box28 := by decide +kernel

def box29 : Box := ⟨(87/125), (211/250), (71/2), (12/125)⟩
theorem price29 : DirectOK box29 := by decide +kernel

def box30 : Box := ⟨(547/1000), (211/250), (71/2), (12/125)⟩

def box31 : Box := ⟨(547/1000), (211/250), (71/2), (12/125)⟩

def box32 : Box := ⟨(547/1000), (211/250), (71/2), (12/125)⟩

def box33 : Box := ⟨(211/250), (1141/1000), (131/5), (7/40)⟩
theorem price33 : DirectOK box33 := by decide +kernel

def box34 : Box := ⟨(1141/1000), (347/200), (257/10), (271/1000)⟩
theorem price34 : DirectOK box34 := by decide +kernel

def box35 : Box := ⟨(547/1000), (211/250), (71/2), (9/125)⟩
theorem price35 : DirectOK box35 := by decide +kernel

def box36 : Box := ⟨(211/250), (1141/1000), (131/5), (131/1000)⟩
theorem price36 : DirectOK box36 := by decide +kernel

def box37 : Box := ⟨(1141/1000), (347/200), (102/5), (32/125)⟩
theorem price37 : DirectOK box37 := by decide +kernel

def box38 : Box := ⟨(347/200), (254/125), (269/5), (217/500)⟩
theorem price38 : DirectOK box38 := by decide +kernel

def box39 : Box := ⟨(347/200), (254/125), (451/10), (391/1000)⟩
theorem price39 : DirectOK box39 := by decide +kernel

def box40 : Box := ⟨(347/200), (254/125), (51/2), (319/1000)⟩
theorem price40 : DirectOK box40 := by decide +kernel

def box41 : Box := ⟨(347/200), (254/125), (201/10), (38/125)⟩
theorem price41 : DirectOK box41 := by decide +kernel

def box42 : Box := ⟨(254/125), (2329/1000), (266/5), (467/1000)⟩
theorem price42 : DirectOK box42 := by decide +kernel

def box43 : Box := ⟨(254/125), (2329/1000), (89/2), (367/1000)⟩
theorem price43 : DirectOK box43 := by decide +kernel

def box44 : Box := ⟨(254/125), (2329/1000), (253/10), (369/1000)⟩
theorem price44 : DirectOK box44 := by decide +kernel

def box45 : Box := ⟨(254/125), (2329/1000), (99/5), (353/1000)⟩
theorem price45 : DirectOK box45 := by decide +kernel

def box46 : Box := ⟨(2329/1000), (1313/500), 53, (467/1000)⟩
theorem price46 : DirectOK box46 := by decide +kernel

def box47 : Box := ⟨(2329/1000), (1313/500), (439/10), (419/1000)⟩
theorem price47 : DirectOK box47 := by decide +kernel

def box48 : Box := ⟨(2329/1000), (1313/500), (251/10), (419/1000)⟩
theorem price48 : DirectOK box48 := by decide +kernel

def box49 : Box := ⟨(2329/1000), (1313/500), (39/2), (81/200)⟩
theorem price49 : DirectOK box49 := by decide +kernel

def box50 : Box := ⟨(1313/500), (2923/1000), (529/10), (467/1000)⟩
theorem price50 : DirectOK box50 := by decide +kernel

def box51 : Box := ⟨(1313/500), (2923/1000), (217/5), (59/125)⟩
theorem price51 : DirectOK box51 := by decide +kernel

def box52 : Box := ⟨(1313/500), (2923/1000), (249/10), (47/100)⟩
theorem price52 : DirectOK box52 := by decide +kernel

def box53 : Box := ⟨(1313/500), (2923/1000), (121/5), (363/1000)⟩
theorem price53 : DirectOK box53 := by decide +kernel

def box54 : Box := ⟨(1313/500), (2923/1000), (99/5), (37/100)⟩
theorem price54 : DirectOK box54 := by decide +kernel

def box55 : Box := ⟨(2923/1000), (3517/1000), (93/2), (609/1000)⟩
theorem price55 : DirectOK box55 := by decide +kernel

def box56 : Box := ⟨(2923/1000), (3517/1000), (307/10), (507/1000)⟩
theorem price56 : DirectOK box56 := by decide +kernel

def box57 : Box := ⟨(2923/1000), (3517/1000), (122/5), (19/40)⟩
theorem price57 : DirectOK box57 := by decide +kernel

def box58 : Box := ⟨(2923/1000), (3517/1000), 28, (377/1000)⟩
theorem price58 : DirectOK box58 := by decide +kernel

def box59 : Box := ⟨(2923/1000), (3517/1000), (114/5), (103/250)⟩
theorem price59 : DirectOK box59 := by decide +kernel

def box60 : Box := ⟨(2923/1000), (3517/1000), (193/10), (1/4)⟩
theorem price60 : DirectOK box60 := by decide +kernel

def box61 : Box := ⟨(2923/1000), (3517/1000), (207/10), (52/125)⟩
theorem price61 : DirectOK box61 := by decide +kernel

def box62 : Box := ⟨(3517/1000), (4111/1000), (501/10), (263/500)⟩
theorem price62 : DirectOK box62 := by decide +kernel

def box63 : Box := ⟨(3517/1000), (4111/1000), (202/5), (279/500)⟩
theorem price63 : DirectOK box63 := by decide +kernel

def box64 : Box := ⟨(3517/1000), (4111/1000), (153/5), (21/40)⟩
theorem price64 : DirectOK box64 := by decide +kernel

def box65 : Box := ⟨(3517/1000), (1907/500), (136/5), (93/200)⟩
theorem price65 : DirectOK box65 := by decide +kernel

def box66 : Box := ⟨(3517/1000), (1907/500), (243/10), (123/250)⟩
theorem price66 : DirectOK box66 := by decide +kernel

def box67 : Box := ⟨(1907/500), (4111/1000), 27, (101/200)⟩
theorem price67 : DirectOK box67 := by decide +kernel

def box68 : Box := ⟨(1907/500), (3963/1000), (121/5), (257/500)⟩
theorem price68 : DirectOK box68 := by decide +kernel

def box69 : Box := ⟨(3963/1000), (4111/1000), 24, (537/1000)⟩
theorem price69 : DirectOK box69 := by decide +kernel

def box70 : Box := ⟨(3517/1000), (4111/1000), (137/5), (451/1000)⟩
theorem price70 : DirectOK box70 := by decide +kernel

def box71 : Box := ⟨(3517/1000), (4111/1000), 24, (457/1000)⟩
theorem price71 : DirectOK box71 := by decide +kernel

def box72 : Box := ⟨(3517/1000), (1907/500), (191/10), (2/5)⟩
theorem price72 : DirectOK box72 := by decide +kernel

def box73 : Box := ⟨(3517/1000), (1907/500), 21, (91/200)⟩
theorem price73 : DirectOK box73 := by decide +kernel

def box74 : Box := ⟨(1907/500), (4111/1000), (189/10), (2/5)⟩
theorem price74 : DirectOK box74 := by decide +kernel

def box75 : Box := ⟨(1907/500), (4111/1000), (118/5), (109/250)⟩
theorem price75 : DirectOK box75 := by decide +kernel

def box76 : Box := ⟨(1907/500), (4111/1000), (107/5), (231/500)⟩
theorem price76 : DirectOK box76 := by decide +kernel

def box77 : Box := ⟨(4111/1000), (2353/500), (248/5), (263/500)⟩
theorem price77 : DirectOK box77 := by decide +kernel

def box78 : Box := ⟨(4111/1000), (2353/500), (397/10), (13/20)⟩
theorem price78 : DirectOK box78 := by decide +kernel

def box79 : Box := ⟨(4111/1000), (2353/500), (301/10), (611/1000)⟩
theorem price79 : DirectOK box79 := by decide +kernel

def box80 : Box := ⟨(4111/1000), (213/50), 24, (147/250)⟩
theorem price80 : DirectOK box80 := by decide +kernel

def box81 : Box := ⟨(213/50), (4409/1000), (239/10), (611/1000)⟩
theorem price81 : DirectOK box81 := by decide +kernel

def box82 : Box := ⟨(4409/1000), (2353/500), (237/10), (329/500)⟩
theorem price82 : DirectOK box82 := by decide +kernel

def box83 : Box := ⟨(2353/500), (53/10), (233/10), 1⟩
theorem price83 : DirectOK box83 := by decide +kernel

def box84 : Box := ⟨(4111/1000), (2353/500), (269/10), (21/40)⟩
theorem price84 : DirectOK box84 := by decide +kernel

def box85 : Box := ⟨(4111/1000), (4409/1000), (93/5), (2/5)⟩
theorem price85 : DirectOK box85 := by decide +kernel

def box86 : Box := ⟨(4111/1000), (4409/1000), (237/10), (497/1000)⟩
theorem price86 : DirectOK box86 := by decide +kernel

def box87 : Box := ⟨(4111/1000), (4409/1000), (104/5), (519/1000)⟩
theorem price87 : DirectOK box87 := by decide +kernel

def box88 : Box := ⟨(4409/1000), (2353/500), (92/5), (683/1000)⟩
theorem price88 : DirectOK box88 := by decide +kernel

def box89 : Box := ⟨(2353/500), (53/10), 17, (117/125)⟩
theorem price89 : DirectOK box89 := by decide +kernel

end Borcea.ScaledDrift.ThreeThousand
