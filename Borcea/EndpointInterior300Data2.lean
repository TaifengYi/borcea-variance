import Borcea.EndpointInterior300Prices

namespace Borcea.ScaledDrift.Interior300
open Borcea.ScaledDrift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def box51 : Box := ⟨(429/500), (243/250), (121/10), (161/500)⟩
theorem price51 : Adjoint box51 (23/100) (6/5) (17/20) := by decide +kernel

def box52 : Box := ⟨(429/500), (243/250), (57/5), (313/1000)⟩
theorem price52 : Adjoint box52 (23/100) (13/10) (17/20) := by decide +kernel

def box53 : Box := ⟨(429/500), (243/250), (59/5), (73/250)⟩
theorem price53 : Adjoint box53 (23/100) (7/5) (17/20) := by decide +kernel

def box54 : Box := ⟨(243/250), (543/500), (119/10), (183/500)⟩
theorem price54 : Adjoint box54 (23/100) (6/5) (17/20) := by decide +kernel

def box55 : Box := ⟨(243/250), (543/500), (119/10), (67/200)⟩
theorem price55 : Adjoint box55 (23/100) (5/4) (17/20) := by decide +kernel

def box56 : Box := ⟨(243/250), (543/500), (58/5), (169/500)⟩
theorem price56 : Adjoint box56 (23/100) (13/10) (17/20) := by decide +kernel

def box57 : Box := ⟨(243/250), (543/500), (23/2), (67/200)⟩
theorem price57 : Adjoint box57 (23/100) (7/5) (17/20) := by decide +kernel

def box58 : Box := ⟨(429/500), (543/500), (53/5), (41/100)⟩

def box59 : Box := ⟨(429/500), (543/500), (53/5), (41/100)⟩

def box60 : Box := ⟨(43/250), (2/5), (131/10), (21/200)⟩
theorem price60 : Adjoint box60 0 (3/2) (17/20) := by decide +kernel

def box61 : Box := ⟨(2/5), (629/1000), (63/5), (43/250)⟩
theorem price61 : Adjoint box61 0 (3/2) (17/20) := by decide +kernel

def box62 : Box := ⟨(629/1000), (429/500), (61/5), (121/500)⟩
theorem price62 : Adjoint box62 0 (3/2) (17/20) := by decide +kernel

def box63 : Box := ⟨(429/500), (543/500), (117/10), (319/1000)⟩
theorem price63 : Adjoint box63 0 (3/2) (17/20) := by decide +kernel

def box64 : Box := ⟨(543/500), 2, (46/5), (23/100)⟩
theorem price64 : Adjoint box64 0 (3/2) (17/20) := by decide +kernel

def box65 : Box := ⟨(543/500), 2, (46/5), (1/4)⟩
theorem price65 : Adjoint box65 (23/100) (3/2) (17/20) := by decide +kernel

def box66 : Box := ⟨(543/500), 2, (78/5), (2/5)⟩
theorem price66 : Adjoint box66 (1/4) (1/2) (17/20) := by decide +kernel

def box67 : Box := ⟨(543/500), (7/5), 16, (457/1000)⟩
theorem price67 : Adjoint box67 (2/5) (1/2) (104/125) := by decide +kernel

def box68 : Box := ⟨(543/500), (563/500), (84/5), (47/100)⟩
theorem price68 : Adjoint box68 (457/1000) (413/1000) (751/1000) := by decide +kernel

def box69 : Box := ⟨(563/500), (233/200), (84/5), (59/125)⟩
theorem price69 : Adjoint box69 (457/1000) (413/1000) (801/1000) := by decide +kernel

def box70 : Box := ⟨(543/500), (563/500), (169/10), (57/125)⟩

def box71 : Box := ⟨(563/500), (233/200), (169/10), (59/125)⟩
theorem price71 : Adjoint box71 (457/1000) (17/40) (801/1000) := by decide +kernel

def box72 : Box := ⟨(543/500), (233/200), (84/5), (233/500)⟩
theorem price72 : Adjoint box72 (457/1000) (219/500) (779/1000) := by decide +kernel

def box73 : Box := ⟨(543/500), (233/200), (169/10), (453/1000)⟩

def box74 : Box := ⟨(543/500), (233/200), (82/5), (121/250)⟩

def box75 : Box := ⟨(543/500), (233/200), (81/5), (58/125)⟩
theorem price75 : Adjoint box75 (457/1000) (1/2) (99/125) := by decide +kernel

def box76 : Box := ⟨(233/200), (1243/1000), (163/10), (121/250)⟩
theorem price76 : Adjoint box76 (457/1000) (9/20) (387/500) := by decide +kernel

def box77 : Box := ⟨(233/200), (1243/1000), (84/5), (477/1000)⟩
theorem price77 : Adjoint box77 (457/1000) (463/1000) (823/1000) := by decide +kernel

def box78 : Box := ⟨(233/200), (1243/1000), (84/5), (117/250)⟩
theorem price78 : Adjoint box78 (457/1000) (19/40) (17/20) := by decide +kernel

def box79 : Box := ⟨(233/200), (1243/1000), (82/5), (471/1000)⟩
theorem price79 : Adjoint box79 (457/1000) (1/2) (17/20) := by decide +kernel

def box80 : Box := ⟨(1243/1000), (7/5), (81/5), (121/250)⟩
theorem price80 : Adjoint box80 (457/1000) (9/20) (17/20) := by decide +kernel

def box81 : Box := ⟨(1243/1000), (7/5), (163/10), (123/250)⟩
theorem price81 : Adjoint box81 (457/1000) (19/40) (819/1000) := by decide +kernel

def box82 : Box := ⟨(1243/1000), (7/5), (163/10), (97/200)⟩
theorem price82 : Adjoint box82 (457/1000) (1/2) (17/20) := by decide +kernel

def box83 : Box := ⟨(1243/1000), (7/5), (167/10), (497/1000)⟩
theorem price83 : Adjoint box83 (97/200) (61/125) (191/250) := by decide +kernel

def box84 : Box := ⟨(1243/1000), (661/500), (84/5), (12/25)⟩

def box85 : Box := ⟨(661/500), (7/5), (84/5), (501/1000)⟩
theorem price85 : Direct box85 := by decide +kernel

def box86 : Box := ⟨(7/5), (1543/1000), (159/10), (501/1000)⟩
theorem price86 : Direct box86 := by decide +kernel

def box87 : Box := ⟨(1543/1000), 2, (78/5), (501/1000)⟩
theorem price87 : Direct box87 := by decide +kernel

def box88 : Box := ⟨(543/500), 2, (78/5), (501/1000)⟩

def box89 : Box := ⟨(543/500), 2, (78/5), (501/1000)⟩

def box90 : Box := ⟨(543/500), (7/5), (133/10), (2/5)⟩
theorem price90 : Adjoint box90 (1/4) (19/20) (17/20) := by decide +kernel

def box91 : Box := ⟨(543/500), (7/5), (131/10), (2/5)⟩
theorem price91 : Adjoint box91 (1/4) 1 (17/20) := by decide +kernel

def box92 : Box := ⟨(543/500), (7/5), (51/5), (13/40)⟩
theorem price92 : Adjoint box92 (1/4) (7/5) (17/20) := by decide +kernel

def box93 : Box := ⟨(543/500), (233/200), (59/5), (79/200)⟩
theorem price93 : Adjoint box93 (13/40) (6/5) (17/20) := by decide +kernel

def box94 : Box := ⟨(233/200), (1243/1000), (117/10), (2/5)⟩
theorem price94 : Adjoint box94 (13/40) (6/5) (17/20) := by decide +kernel

def box95 : Box := ⟨(543/500), (1243/1000), (121/10), (377/1000)⟩
theorem price95 : Adjoint box95 (13/40) (5/4) (17/20) := by decide +kernel

def box96 : Box := ⟨(543/500), (1243/1000), (59/5), (19/50)⟩
theorem price96 : Adjoint box96 (13/40) (13/10) (17/20) := by decide +kernel

def box97 : Box := ⟨(543/500), (1243/1000), (23/2), (383/1000)⟩
theorem price97 : Adjoint box97 (13/40) (27/20) (17/20) := by decide +kernel

def box98 : Box := ⟨(543/500), (1243/1000), (58/5), (187/500)⟩
theorem price98 : Adjoint box98 (13/40) (7/5) (17/20) := by decide +kernel

def box99 : Box := ⟨(1243/1000), (7/5), (23/2), (2/5)⟩
theorem price99 : Adjoint box99 (13/40) (6/5) (17/20) := by decide +kernel

def box100 : Box := ⟨(1243/1000), (7/5), (109/10), (2/5)⟩
theorem price100 : Adjoint box100 (13/40) (13/10) (17/20) := by decide +kernel

end Borcea.ScaledDrift.Interior300
