import Borcea.EndpointInterior300Prices

namespace Borcea.ScaledDrift.Interior300
open Borcea.ScaledDrift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def box1 : Box := ⟨(43/250), (2/5), (82/5), (171/1000)⟩
theorem price1 : Adjoint box1 0 (7/10) (17/20) := by decide +kernel

def box2 : Box := ⟨(43/250), (2/5), (74/5), (33/250)⟩
theorem price2 : Adjoint box2 0 1 (17/20) := by decide +kernel

def box3 : Box := ⟨(43/250), (2/5), (131/10), (123/1000)⟩
theorem price3 : Adjoint box3 0 (6/5) (17/20) := by decide +kernel

def box4 : Box := ⟨(43/250), (2/5), (127/10), (29/250)⟩
theorem price4 : Adjoint box4 0 (7/5) (17/20) := by decide +kernel

def box5 : Box := ⟨(2/5), (629/1000), (167/10), (23/100)⟩
theorem price5 : Adjoint box5 0 (1/2) (17/20) := by decide +kernel

def box6 : Box := ⟨(2/5), (629/1000), (111/10), (23/200)⟩
theorem price6 : Adjoint box6 0 (7/5) (17/20) := by decide +kernel

def box7 : Box := ⟨(2/5), (629/1000), (71/5), (23/100)⟩
theorem price7 : Adjoint box7 (23/200) 1 (17/20) := by decide +kernel

def box8 : Box := ⟨(2/5), (629/1000), (63/5), (1/5)⟩
theorem price8 : Adjoint box8 (23/200) (6/5) (17/20) := by decide +kernel

def box9 : Box := ⟨(2/5), (103/200), (61/5), (31/200)⟩
theorem price9 : Adjoint box9 (23/200) (7/5) (17/20) := by decide +kernel

def box10 : Box := ⟨(103/200), (629/1000), (117/10), (99/500)⟩
theorem price10 : Adjoint box10 (23/200) (7/5) (17/20) := by decide +kernel

def box11 : Box := ⟨(629/1000), (429/500), (82/5), (23/100)⟩
theorem price11 : Adjoint box11 0 (1/2) (17/20) := by decide +kernel

def box12 : Box := ⟨(629/1000), (429/500), (54/5), (23/200)⟩
theorem price12 : Adjoint box12 0 (7/5) (17/20) := by decide +kernel

def box13 : Box := ⟨(629/1000), (93/125), 11, (23/100)⟩
theorem price13 : Adjoint box13 (23/200) (7/5) (17/20) := by decide +kernel

def box14 : Box := ⟨(93/125), (429/500), (54/5), (23/100)⟩
theorem price14 : Adjoint box14 (23/200) (7/5) (17/20) := by decide +kernel

def box15 : Box := ⟨(429/500), (543/500), (53/5), (23/100)⟩
theorem price15 : Adjoint box15 0 (7/5) (17/20) := by decide +kernel

def box16 : Box := ⟨(43/250), (2/5), (84/5), (167/1000)⟩

def box17 : Box := ⟨(2/5), (103/200), (167/10), (27/125)⟩

def box18 : Box := ⟨(103/200), (629/1000), (167/10), (33/125)⟩
theorem price18 : Adjoint box18 (23/100) (1/2) (17/20) := by decide +kernel

def box19 : Box := ⟨(629/1000), (93/125), (33/2), (79/250)⟩
theorem price19 : Adjoint box19 (23/100) (1/2) (17/20) := by decide +kernel

def box20 : Box := ⟨(93/125), (429/500), (82/5), (367/1000)⟩
theorem price20 : Adjoint box20 (23/100) (1/2) (203/250) := by decide +kernel

def box21 : Box := ⟨(429/500), (183/200), (82/5), (391/1000)⟩
theorem price21 : Adjoint box21 (23/100) (1/2) (17/20) := by decide +kernel

def box22 : Box := ⟨(183/200), (243/250), (82/5), (83/200)⟩
theorem price22 : Adjoint box22 (23/100) (1/2) (811/1000) := by decide +kernel

def box23 : Box := ⟨(243/250), (543/500), (163/10), (1/4)⟩
theorem price23 : Adjoint box23 (23/100) (1/2) (17/20) := by decide +kernel

def box24 : Box := ⟨(243/250), (1029/1000), (33/2), (437/1000)⟩
theorem price24 : Adjoint box24 (1/4) (9/20) (31/40) := by decide +kernel

def box25 : Box := ⟨(243/250), (1029/1000), (163/10), (407/1000)⟩
theorem price25 : Adjoint box25 (1/4) (1/2) (17/20) := by decide +kernel

def box26 : Box := ⟨(1029/1000), (543/500), (163/10), (2/5)⟩
theorem price26 : Adjoint box26 (1/4) (1/2) (17/20) := by decide +kernel

def box27 : Box := ⟨(1029/1000), (529/500), (82/5), (113/250)⟩
theorem price27 : Adjoint box27 (2/5) (9/20) (777/1000) := by decide +kernel

def box28 : Box := ⟨(1029/1000), (529/500), (163/10), (419/1000)⟩
theorem price28 : Adjoint box28 (2/5) (1/2) (17/20) := by decide +kernel

def box29 : Box := ⟨(529/500), (543/500), (33/2), (461/1000)⟩
theorem price29 : Adjoint box29 (2/5) (17/40) (767/1000) := by decide +kernel

def box30 : Box := ⟨(529/500), (543/500), (82/5), (89/200)⟩
theorem price30 : Adjoint box30 (2/5) (9/20) (17/20) := by decide +kernel

def box31 : Box := ⟨(529/500), (543/500), (163/10), (43/100)⟩
theorem price31 : Adjoint box31 (2/5) (1/2) (17/20) := by decide +kernel

def box32 : Box := ⟨(1029/1000), (543/500), (163/10), (467/1000)⟩

def box33 : Box := ⟨(43/250), (543/500), (163/10), (467/1000)⟩

def box34 : Box := ⟨(43/250), (2/5), (74/5), (163/1000)⟩

def box35 : Box := ⟨(2/5), (103/200), (29/2), (107/500)⟩

def box36 : Box := ⟨(103/200), (629/1000), (71/5), (133/500)⟩
theorem price36 : Adjoint box36 (23/100) 1 (17/20) := by decide +kernel

def box37 : Box := ⟨(43/250), (629/1000), (111/10), (227/1000)⟩

def box38 : Box := ⟨(629/1000), (429/500), (31/2), (333/1000)⟩
theorem price38 : Adjoint box38 (23/100) (3/4) (167/200) := by decide +kernel

def box39 : Box := ⟨(629/1000), (429/500), (69/5), (291/1000)⟩
theorem price39 : Adjoint box39 (23/100) 1 (17/20) := by decide +kernel

def box40 : Box := ⟨(429/500), (243/250), (153/10), (191/500)⟩
theorem price40 : Adjoint box40 (23/100) (3/4) (17/20) := by decide +kernel

def box41 : Box := ⟨(243/250), (543/500), (79/5), (413/1000)⟩
theorem price41 : Adjoint box41 (23/100) (5/8) (17/20) := by decide +kernel

def box42 : Box := ⟨(243/250), (543/500), (151/10), (187/500)⟩
theorem price42 : Adjoint box42 (23/100) (3/4) (17/20) := by decide +kernel

def box43 : Box := ⟨(429/500), (243/250), (68/5), (167/500)⟩
theorem price43 : Adjoint box43 (23/100) 1 (17/20) := by decide +kernel

def box44 : Box := ⟨(243/250), (543/500), (67/5), (379/1000)⟩
theorem price44 : Adjoint box44 (23/100) 1 (17/20) := by decide +kernel

def box45 : Box := ⟨(629/1000), (93/125), (62/5), (241/1000)⟩
theorem price45 : Adjoint box45 (23/100) (6/5) (17/20) := by decide +kernel

def box46 : Box := ⟨(629/1000), (93/125), (119/10), (23/100)⟩
theorem price46 : Adjoint box46 (23/100) (13/10) (17/20) := by decide +kernel

def box47 : Box := ⟨(629/1000), (93/125), (62/5), (213/1000)⟩

def box48 : Box := ⟨(93/125), (429/500), (61/5), (141/500)⟩
theorem price48 : Adjoint box48 (23/100) (6/5) (17/20) := by decide +kernel

def box49 : Box := ⟨(93/125), (429/500), (23/2), (137/500)⟩
theorem price49 : Adjoint box49 (23/100) (13/10) (17/20) := by decide +kernel

def box50 : Box := ⟨(93/125), (429/500), (121/10), (251/1000)⟩
theorem price50 : Adjoint box50 (23/100) (7/5) (17/20) := by decide +kernel

end Borcea.ScaledDrift.Interior300
