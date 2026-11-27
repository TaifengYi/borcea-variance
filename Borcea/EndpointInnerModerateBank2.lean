import Borcea.EndpointInnerModeratePrices

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def box57 : Box := ⟨(1773/2500), (1869/2500), (169/10), (461/1250)⟩

def box58 : Box := ⟨(1869/2500), (1917/2500), (86/5), (961/2500)⟩
theorem price58 : Adjoint box58 (3/8) (7/25) (113/400) (17/20) := by decide +kernel

def box59 : Box := ⟨(1869/2500), (1917/2500), (86/5), (3817/10000)⟩
theorem price59 : Adjoint box59 (3/8) (113/400) (57/200) (17/20) := by decide +kernel

def box60 : Box := ⟨(1869/2500), (1917/2500), (171/10), (1909/5000)⟩
theorem price60 : Adjoint box60 (3/8) (57/200) (29/100) (17/20) := by decide +kernel

def box61 : Box := ⟨(1917/2500), (1941/2500), (86/5), (3893/10000)⟩
theorem price61 : Adjoint box61 (3/8) (7/25) (113/400) (17/20) := by decide +kernel

def box62 : Box := ⟨(1917/2500), (1941/2500), (86/5), (773/2000)⟩
theorem price62 : Adjoint box62 (3/8) (113/400) (57/200) (17/20) := by decide +kernel

def box63 : Box := ⟨(1941/2500), (393/500), (171/10), (31/80)⟩
theorem price63 : Adjoint box63 (3/8) (7/25) (57/200) (17/20) := by decide +kernel

def box64 : Box := ⟨(1941/2500), (393/500), (86/5), (393/1000)⟩
theorem price64 : Adjoint box64 (31/80) (7/25) (113/400) (17/20) := by decide +kernel

def box65 : Box := ⟨(1941/2500), (393/500), (86/5), (1951/5000)⟩
theorem price65 : Adjoint box65 (31/80) (113/400) (57/200) (17/20) := by decide +kernel

def box66 : Box := ⟨(1917/2500), (1941/2500), (171/10), (1933/5000)⟩
theorem price66 : Adjoint box66 (3/8) (57/200) (29/100) (17/20) := by decide +kernel

def box67 : Box := ⟨(1941/2500), (393/500), (171/10), (1957/5000)⟩
theorem price67 : Adjoint box67 (3/8) (57/200) (29/100) (17/20) := by decide +kernel

def box68 : Box := ⟨(1869/2500), (393/500), 17, (797/2000)⟩

def box69 : Box := ⟨(1869/2500), (1917/2500), 17, (19/50)⟩
theorem price69 : Adjoint box69 (3/8) (29/100) (3/10) (17/20) := by decide +kernel

def box70 : Box := ⟨(1917/2500), (393/500), (171/10), (3859/10000)⟩
theorem price70 : Adjoint box70 (3/8) (29/100) (59/200) (17/20) := by decide +kernel

def box71 : Box := ⟨(1917/2500), (393/500), (171/10), (1903/5000)⟩
theorem price71 : Adjoint box71 (3/8) (59/200) (3/10) (17/20) := by decide +kernel

def box72 : Box := ⟨(1917/2500), (393/500), 17, (3881/10000)⟩

def box73 : Box := ⟨(1869/2500), (393/500), 17, (379/1000)⟩
theorem price73 : Adjoint box73 (3/8) (3/10) (31/100) (17/20) := by decide +kernel

def box74 : Box := ⟨(1773/2500), (393/500), (169/10), (507/1250)⟩

def box75 : Box := ⟨(1773/2500), (393/500), (169/10), (1863/5000)⟩

def box76 : Box := ⟨(1773/2500), (393/500), (84/5), (3611/10000)⟩

def box77 : Box := ⟨(1773/2500), (393/500), (84/5), (4117/10000)⟩

def box78 : Box := ⟨(1773/2500), (393/500), (167/10), (371/1000)⟩
theorem price78 : Adjoint box78 (1/4) (17/50) (2/5) (17/20) := by decide +kernel

def box79 : Box := ⟨(393/500), (7/5), (82/5), (1/4)⟩
theorem price79 : Direct box79 (7/25) := by decide +kernel

def box80 : Box := ⟨(393/500), (7/5), (82/5), (3/8)⟩
theorem price80 : Adjoint box80 (1/4) (7/25) (2/5) (17/20) := by decide +kernel

def box81 : Box := ⟨(393/500), (2157/2500), (84/5), (31/80)⟩
theorem price81 : Adjoint box81 (3/8) (7/25) (17/50) (17/20) := by decide +kernel

def box82 : Box := ⟨(393/500), (2061/2500), 17, (1969/5000)⟩
theorem price82 : Adjoint box82 (31/80) (7/25) (29/100) (17/20) := by decide +kernel

def box83 : Box := ⟨(393/500), (2061/2500), 17, (1969/5000)⟩
theorem price83 : Adjoint box83 (31/80) (29/100) (3/10) (17/20) := by decide +kernel

def box84 : Box := ⟨(393/500), (2013/2500), (86/5), (3969/10000)⟩
theorem price84 : Adjoint box84 (1969/5000) (7/25) (113/400) (17/20) := by decide +kernel

end Borcea.ScaledDrift.InnerModerate
