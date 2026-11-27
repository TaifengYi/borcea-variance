import Borcea.EndpointInnerModeratePrices

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def box113 : Box := ⟨(2013/2500), (2061/2500), (171/10), (2001/5000)⟩

def box114 : Box := ⟨(2013/2500), (2061/2500), (86/5), (401/1000)⟩
theorem price114 : Adjoint box114 (2/5) (113/400) (57/200) (211/250) := by decide +kernel

def box115 : Box := ⟨(2013/2500), (2061/2500), (171/10), (501/1250)⟩

def box116 : Box := ⟨(2013/2500), (2037/2500), (86/5), (801/2000)⟩
theorem price116 : Adjoint box116 (2/5) (57/200) (23/80) (211/250) := by decide +kernel

def box117 : Box := ⟨(2037/2500), (2061/2500), (86/5), (251/625)⟩
theorem price117 : Adjoint box117 (2/5) (57/200) (23/80) (211/250) := by decide +kernel

def box118 : Box := ⟨(2013/2500), (2037/2500), (86/5), (3977/10000)⟩

def box119 : Box := ⟨(2037/2500), (2061/2500), (86/5), (4023/10000)⟩
theorem price119 : Adjoint box119 (2/5) (23/80) (29/100) (21/25) := by decide +kernel

def box120 : Box := ⟨(393/500), (2061/2500), 17, (201/500)⟩

def box121 : Box := ⟨(393/500), (2013/2500), 17, (248/625)⟩

def box122 : Box := ⟨(2013/2500), (2061/2500), (86/5), (999/2500)⟩

def box123 : Box := ⟨(2013/2500), (2061/2500), (86/5), (248/625)⟩

def box124 : Box := ⟨(2013/2500), (2061/2500), (171/10), (397/1000)⟩

def box125 : Box := ⟨(2061/2500), (2157/2500), 17, (4023/10000)⟩
theorem price125 : Adjoint box125 (2/5) (7/25) (29/100) (21/25) := by decide +kernel

def box126 : Box := ⟨(2061/2500), (2157/2500), (171/10), (1009/2500)⟩
theorem price126 : Adjoint box126 (2/5) (29/100) (59/200) (21/25) := by decide +kernel

def box127 : Box := ⟨(2061/2500), (417/500), (171/10), (251/625)⟩
theorem price127 : Adjoint box127 (2/5) (59/200) (3/10) (211/250) := by decide +kernel

def box128 : Box := ⟨(417/500), (2109/2500), (171/10), (4047/10000)⟩
theorem price128 : Adjoint box128 (2/5) (59/200) (3/10) (17/20) := by decide +kernel

def box129 : Box := ⟨(2109/2500), (2157/2500), (171/10), (4047/10000)⟩
theorem price129 : Adjoint box129 (2/5) (59/200) (3/10) (17/20) := by decide +kernel

def box130 : Box := ⟨(2157/2500), (1879/2000), (86/5), (4047/10000)⟩
theorem price130 : Adjoint box130 (2/5) (7/25) (3/10) (17/20) := by decide +kernel

def box131 : Box := ⟨(393/500), (1879/2000), (84/5), (809/2000)⟩

def box132 : Box := ⟨(393/500), (1879/2000), (84/5), (101/250)⟩

def box133 : Box := ⟨(393/500), (1879/2000), (84/5), (252/625)⟩

def box134 : Box := ⟨(393/500), (2061/2500), (169/10), (1991/5000)⟩

def box135 : Box := ⟨(393/500), (2061/2500), (169/10), (1927/5000)⟩

def box136 : Box := ⟨(2061/2500), (2157/2500), (169/10), (2041/5000)⟩
theorem price136 : Adjoint box136 (2/5) (3/10) (5/16) (167/200) := by decide +kernel

def box137 : Box := ⟨(2061/2500), (2157/2500), (169/10), (2017/5000)⟩
theorem price137 : Adjoint box137 (2/5) (5/16) (13/40) (21/25) := by decide +kernel

def box138 : Box := ⟨(393/500), (2157/2500), (84/5), (1983/5000)⟩

def box139 : Box := ⟨(2157/2500), (1879/2000), (167/10), (2047/5000)⟩
theorem price139 : Adjoint box139 (2/5) (3/10) (7/20) (17/20) := by decide +kernel

def box140 : Box := ⟨(2157/2500), (2253/2500), (169/10), (4073/10000)⟩

end Borcea.ScaledDrift.InnerModerate
