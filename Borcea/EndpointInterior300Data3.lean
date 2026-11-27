import Borcea.EndpointInterior300Prices

namespace Borcea.ScaledDrift.Interior300
open Borcea.ScaledDrift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def box101 : Box := ⟨(1243/1000), (7/5), (107/10), (2/5)⟩
theorem price101 : Adjoint box101 (13/40) (7/5) (17/20) := by decide +kernel

def box102 : Box := ⟨(7/5), (1543/1000), (101/10), (2/5)⟩
theorem price102 : Adjoint box102 (1/4) (7/5) (17/20) := by decide +kernel

def box103 : Box := ⟨(1543/1000), 2, (97/10), (2/5)⟩
theorem price103 : Direct box103 := by decide +kernel

def box104 : Box := ⟨(543/500), (1201/1000), (157/10), (459/1000)⟩
theorem price104 : Adjoint box104 (2/5) (5/8) (821/1000) := by decide +kernel

def box105 : Box := ⟨(543/500), (1201/1000), 15, (417/1000)⟩
theorem price105 : Adjoint box105 (2/5) (3/4) (17/20) := by decide +kernel

def box106 : Box := ⟨(1201/1000), (629/500), (78/5), (121/250)⟩
theorem price106 : Adjoint box106 (2/5) (5/8) (33/40) := by decide +kernel

def box107 : Box := ⟨(629/500), (263/200), 16, (247/500)⟩
theorem price107 : Adjoint box107 (2/5) (133/250) (17/20) := by decide +kernel

def box108 : Box := ⟨(629/500), (263/200), 16, (237/500)⟩
theorem price108 : Adjoint box108 (2/5) (563/1000) (17/20) := by decide +kernel

def box109 : Box := ⟨(629/500), (263/200), (31/2), (59/125)⟩
theorem price109 : Adjoint box109 (2/5) (5/8) (17/20) := by decide +kernel

def box110 : Box := ⟨(1201/1000), (263/200), (74/5), (463/1000)⟩
theorem price110 : Adjoint box110 (2/5) (3/4) (17/20) := by decide +kernel

def box111 : Box := ⟨(543/500), (263/200), (74/5), (267/500)⟩

def box112 : Box := ⟨(263/200), (1543/1000), (153/10), (19/40)⟩
theorem price112 : Adjoint box112 (2/5) (5/8) (17/20) := by decide +kernel

def box113 : Box := ⟨(263/200), (1429/1000), (161/10), (511/1000)⟩
theorem price113 : Direct box113 := by decide +kernel

def box114 : Box := ⟨(263/200), (1429/1000), (161/10), (64/125)⟩
theorem price114 : Direct box114 := by decide +kernel

def box115 : Box := ⟨(263/200), (1429/1000), 16, (62/125)⟩
theorem price115 : Adjoint box115 (19/40) (297/500) (17/20) := by decide +kernel

def box116 : Box := ⟨(263/200), (1429/1000), 16, (12/25)⟩
theorem price116 : Adjoint box116 (19/40) (5/8) (17/20) := by decide +kernel

def box117 : Box := ⟨(1429/1000), (1543/1000), (153/10), (271/500)⟩
theorem price117 : Direct box117 := by decide +kernel

def box118 : Box := ⟨(263/200), (1543/1000), (153/10), (271/500)⟩

def box119 : Box := ⟨(263/200), (1429/1000), (151/10), (493/1000)⟩
theorem price119 : Adjoint box119 (2/5) (86/125) (17/20) := by decide +kernel

def box120 : Box := ⟨(263/200), (1429/1000), (147/10), (239/500)⟩
theorem price120 : Adjoint box120 (2/5) (3/4) (17/20) := by decide +kernel

def box121 : Box := ⟨(1429/1000), (743/500), (73/5), (53/100)⟩
theorem price121 : Direct box121 := by decide +kernel

def box122 : Box := ⟨(743/500), (1543/1000), (73/5), (11/20)⟩
theorem price122 : Direct box122 := by decide +kernel

def box123 : Box := ⟨(543/500), (1543/1000), (73/5), (73/125)⟩

def box124 : Box := ⟨(543/500), (263/200), 14, (439/1000)⟩
theorem price124 : Adjoint box124 (2/5) (7/8) (17/20) := by decide +kernel

def box125 : Box := ⟨(543/500), (263/200), 14, (403/1000)⟩
theorem price125 : Adjoint box125 (2/5) (469/500) (17/20) := by decide +kernel

def box126 : Box := ⟨(543/500), (263/200), (137/10), (397/1000)⟩

def box127 : Box := ⟨(263/200), (1429/1000), (69/5), (121/250)⟩
theorem price127 : Adjoint box127 (2/5) (7/8) (17/20) := by decide +kernel

def box128 : Box := ⟨(263/200), (1429/1000), (129/10), (19/40)⟩
theorem price128 : Adjoint box128 (2/5) 1 (17/20) := by decide +kernel

def box129 : Box := ⟨(1429/1000), (1543/1000), (137/10), (263/500)⟩
theorem price129 : Direct box129 := by decide +kernel

def box130 : Box := ⟨(1429/1000), (1543/1000), (64/5), (517/1000)⟩
theorem price130 : Direct box130 := by decide +kernel

def box131 : Box := ⟨(263/200), (1543/1000), (64/5), (563/1000)⟩

def box132 : Box := ⟨(543/500), (1201/1000), (25/2), (77/200)⟩

def box133 : Box := ⟨(543/500), (1201/1000), 12, (383/1000)⟩

def box134 : Box := ⟨(543/500), (1201/1000), (57/5), (387/1000)⟩

def box135 : Box := ⟨(543/500), (1201/1000), (56/5), (19/50)⟩

def box136 : Box := ⟨(543/500), (1201/1000), (52/5), (231/500)⟩

def box137 : Box := ⟨(1201/1000), (263/200), (123/10), (107/250)⟩
theorem price137 : Adjoint box137 (2/5) (11/10) (17/20) := by decide +kernel

def box138 : Box := ⟨(1201/1000), (263/200), (59/5), (213/500)⟩
theorem price138 : Adjoint box138 (2/5) (6/5) (17/20) := by decide +kernel

def box139 : Box := ⟨(1201/1000), (263/200), (25/2), (193/500)⟩

def box140 : Box := ⟨(1201/1000), (263/200), (121/10), (49/125)⟩

def box141 : Box := ⟨(1201/1000), (263/200), (59/5), (79/200)⟩

def box142 : Box := ⟨(1201/1000), (263/200), (23/2), (399/1000)⟩

def box143 : Box := ⟨(543/500), (263/200), (103/10), (511/1000)⟩

def box144 : Box := ⟨(543/500), (263/200), (103/10), (511/1000)⟩

def box145 : Box := ⟨(263/200), (1429/1000), (27/2), (53/125)⟩
theorem price145 : Adjoint box145 (2/5) (21/20) (17/20) := by decide +kernel

def box146 : Box := ⟨(263/200), (1429/1000), (66/5), (423/1000)⟩
theorem price146 : Adjoint box146 (2/5) (11/10) (17/20) := by decide +kernel

def box147 : Box := ⟨(263/200), (1429/1000), (129/10), (423/1000)⟩
theorem price147 : Adjoint box147 (2/5) (23/20) (17/20) := by decide +kernel

def box148 : Box := ⟨(263/200), (1429/1000), (63/5), (17/40)⟩
theorem price148 : Adjoint box148 (2/5) (6/5) (17/20) := by decide +kernel

def box149 : Box := ⟨(1429/1000), (1543/1000), (133/10), (93/200)⟩
theorem price149 : Adjoint box149 (2/5) (21/20) (17/20) := by decide +kernel

def box150 : Box := ⟨(1429/1000), (1543/1000), 13, (58/125)⟩
theorem price150 : Adjoint box150 (2/5) (11/10) (17/20) := by decide +kernel

end Borcea.ScaledDrift.Interior300
