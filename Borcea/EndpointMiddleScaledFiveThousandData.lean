import Borcea.EndpointMiddleScaledPanels

namespace Borcea.ScaledDrift.FiveThousand
open Borcea.ScaledDrift

set_option maxHeartbeats 0
set_option maxRecDepth 100000

def box1 : Box := ⟨(707/1000), (743/1000), (352/5), (233/1000)⟩
def box2 : Box := ⟨(743/1000), (779/1000), (352/5), (61/250)⟩
def box3 : Box := ⟨(779/1000), (851/1000), (352/5), (133/500)⟩
def box4 : Box := ⟨(851/1000), (497/500), (352/5), (311/1000)⟩
def box5 : Box := ⟨(497/500), (569/500), (703/10), (357/1000)⟩
def box6 : Box := ⟨(569/500), (641/500), (703/10), (401/1000)⟩
def box7 : Box := ⟨(641/500), (232/125), (351/5), (401/1000)⟩
def box8 : Box := ⟨(707/1000), (497/500), (627/10), (191/1000)⟩
def box9 : Box := ⟨(497/500), (641/500), (309/5), (249/1000)⟩
def box10 : Box := ⟨(641/500), (232/125), (601/10), (371/1000)⟩
def box11 : Box := ⟨(707/1000), (641/500), 39, (33/250)⟩
def box12 : Box := ⟨(641/500), (232/125), (269/10), (69/250)⟩
def box13 : Box := ⟨(232/125), (751/250), (673/10), (517/1000)⟩
def box14 : Box := ⟨(232/125), (751/250), (115/2), (59/200)⟩
def box15 : Box := ⟨(232/125), (751/250), (327/10), (46/125)⟩
def box16 : Box := ⟨(232/125), (751/250), (51/2), (177/500)⟩
def box17 : Box := ⟨(751/250), (519/125), (331/5), (517/1000)⟩
def box18 : Box := ⟨(751/250), (519/125), (111/2), (211/500)⟩
def box19 : Box := ⟨(751/250), (519/125), (206/5), (101/250)⟩
def box20 : Box := ⟨(751/250), (519/125), (159/5), (109/250)⟩
def box21 : Box := ⟨(751/250), (519/125), (181/5), (69/200)⟩
def box22 : Box := ⟨(519/125), (53/10), (647/10), (263/500)⟩
def box23 : Box := ⟨(519/125), (53/10), (261/5), (557/1000)⟩
def box24 : Box := ⟨(519/125), (53/10), (79/2), (131/250)⟩
def box25 : Box := ⟨(519/125), (2363/500), (63/2), (497/1000)⟩
def box26 : Box := ⟨(2363/500), (53/10), (349/10), (503/1000)⟩
def box27 : Box := ⟨(2363/500), (53/10), (311/10), (107/200)⟩
def box28 : Box := ⟨(519/125), (53/10), (351/10), (453/1000)⟩
def box29 : Box := ⟨(751/250), (519/125), (253/10), (109/250)⟩
def box30 : Box := ⟨(519/125), (2363/500), (124/5), (401/1000)⟩
def box31 : Box := ⟨(519/125), (2363/500), (261/10), (481/1000)⟩
def box32 : Box := ⟨(2363/500), (5013/1000), (123/5), (501/1000)⟩
def box33 : Box := ⟨(5013/1000), (53/10), (122/5), (501/1000)⟩
def box34 : Box := ⟨(2363/500), (53/10), (63/2), (447/1000)⟩
def box35 : Box := ⟨(2363/500), (53/10), (281/10), (461/1000)⟩

theorem price1 : price box1≤81/100 := by decide +kernel

theorem price2 : price box2≤81/100 := by decide +kernel

theorem price3 : price box3≤81/100 := by decide +kernel

theorem price4 : price box4≤81/100 := by decide +kernel

theorem price5 : price box5≤81/100 := by decide +kernel

theorem price6 : price box6≤81/100 := by decide +kernel

theorem price7 : price box7≤81/100 := by decide +kernel

theorem price8 : price box8≤81/100 := by decide +kernel

theorem price9 : price box9≤81/100 := by decide +kernel

theorem price10 : price box10≤81/100 := by decide +kernel

theorem price11 : price box11≤81/100 := by decide +kernel

theorem price12 : price box12≤81/100 := by decide +kernel

theorem price13 : price box13≤81/100 := by decide +kernel

theorem price14 : price box14≤81/100 := by decide +kernel

theorem price15 : price box15≤81/100 := by decide +kernel

theorem price16 : price box16≤81/100 := by decide +kernel

theorem price17 : price box17≤81/100 := by decide +kernel

theorem price18 : price box18≤81/100 := by decide +kernel

theorem price19 : price box19≤81/100 := by decide +kernel

theorem price20 : price box20≤81/100 := by decide +kernel

theorem price21 : price box21≤81/100 := by decide +kernel

theorem price22 : price box22≤81/100 := by decide +kernel

theorem price23 : price box23≤81/100 := by decide +kernel

theorem price24 : price box24≤81/100 := by decide +kernel

theorem price25 : price box25≤81/100 := by decide +kernel

theorem price26 : price box26≤81/100 := by decide +kernel

theorem price27 : price box27≤81/100 := by decide +kernel

theorem price28 : price box28≤81/100 := by decide +kernel

theorem price29 : price box29≤81/100 := by decide +kernel

theorem price30 : price box30≤81/100 := by decide +kernel

theorem price31 : price box31≤81/100 := by decide +kernel

theorem price32 : price box32≤81/100 := by decide +kernel

theorem price33 : price box33≤81/100 := by decide +kernel

theorem price34 : price box34≤81/100 := by decide +kernel

theorem price35 : price box35≤81/100 := by decide +kernel

end Borcea.ScaledDrift.FiveThousand
