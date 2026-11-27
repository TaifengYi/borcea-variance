import Borcea.EndpointInnerModeratePrices

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def box85 : Box := ⟨(393/500), (2013/2500), (86/5), (3969/10000)⟩
theorem price85 : Adjoint box85 (1969/5000) (113/400) (57/200) (17/20) := by decide +kernel

def box86 : Box := ⟨(393/500), (2013/2500), (86/5), (3963/10000)⟩
theorem price86 : Adjoint box86 (1969/5000) (57/200) (23/80) (17/20) := by decide +kernel

def box87 : Box := ⟨(393/500), (2013/2500), (86/5), (787/2000)⟩

def box88 : Box := ⟨(393/500), (1989/2500), (86/5), (397/1000)⟩
theorem price88 : Adjoint box88 (3969/10000) (7/25) (113/400) (17/20) := by decide +kernel

def box89 : Box := ⟨(393/500), (1989/2500), (86/5), (1971/5000)⟩

def box90 : Box := ⟨(393/500), (1989/2500), (171/10), (3943/10000)⟩

def box91 : Box := ⟨(1989/2500), (2001/2500), (86/5), (1997/5000)⟩
theorem price91 : Adjoint box91 (3969/10000) (7/25) (113/400) (849/1000) := by decide +kernel

def box92 : Box := ⟨(2001/2500), (2013/2500), (86/5), (2/5)⟩
theorem price92 : Adjoint box92 (3969/10000) (7/25) (113/400) (849/1000) := by decide +kernel

def box93 : Box := ⟨(1989/2500), (2013/2500), (86/5), (3989/10000)⟩
theorem price93 : Adjoint box93 (3969/10000) (113/400) (57/200) (849/1000) := by decide +kernel

def box94 : Box := ⟨(1989/2500), (2013/2500), (86/5), (3961/10000)⟩

def box95 : Box := ⟨(1989/2500), (2013/2500), (86/5), (3933/10000)⟩

def box96 : Box := ⟨(393/500), (2013/2500), (171/10), (3937/10000)⟩

def box97 : Box := ⟨(393/500), (2013/2500), (171/10), (3883/10000)⟩

def box98 : Box := ⟨(2013/2500), (2061/2500), 17, (2/5)⟩
theorem price98 : Adjoint box98 (1969/5000) (7/25) (29/100) (17/20) := by decide +kernel

def box99 : Box := ⟨(2013/2500), (2061/2500), 17, (2/5)⟩
theorem price99 : Adjoint box99 (1969/5000) (29/100) (3/10) (17/20) := by decide +kernel

def box100 : Box := ⟨(393/500), (2061/2500), 17, (991/2500)⟩
theorem price100 : Adjoint box100 (31/80) (3/10) (31/100) (17/20) := by decide +kernel

def box101 : Box := ⟨(393/500), (2061/2500), (84/5), (3959/10000)⟩
theorem price101 : Adjoint box101 (31/80) (31/100) (17/50) (17/20) := by decide +kernel

def box102 : Box := ⟨(2061/2500), (2157/2500), (84/5), (2/5)⟩
theorem price102 : Adjoint box102 (31/80) (7/25) (17/50) (17/20) := by decide +kernel

def box103 : Box := ⟨(393/500), (2157/2500), (167/10), (3967/10000)⟩
theorem price103 : Adjoint box103 (3/8) (17/50) (2/5) (17/20) := by decide +kernel

def box104 : Box := ⟨(2157/2500), (1879/2000), (83/5), (2/5)⟩
theorem price104 : Adjoint box104 (3/8) (7/25) (2/5) (17/20) := by decide +kernel

def box105 : Box := ⟨(393/500), (1989/2500), (171/10), (3997/10000)⟩

def box106 : Box := ⟨(1989/2500), (2001/2500), (86/5), (499/1250)⟩

def box107 : Box := ⟨(2001/2500), (2013/2500), (86/5), (2/5)⟩
theorem price107 : Adjoint box107 (2/5) (7/25) (2813/10000) (849/1000) := by decide +kernel

def box108 : Box := ⟨(2001/2500), (2013/2500), (86/5), (3997/10000)⟩

def box109 : Box := ⟨(1989/2500), (2013/2500), (86/5), (3987/10000)⟩

def box110 : Box := ⟨(393/500), (2013/2500), (171/10), (997/2500)⟩

def box111 : Box := ⟨(2013/2500), (2037/2500), (86/5), (4003/10000)⟩
theorem price111 : Adjoint box111 (2/5) (7/25) (113/400) (211/250) := by decide +kernel

def box112 : Box := ⟨(2037/2500), (2061/2500), (173/10), (4003/10000)⟩
theorem price112 : Adjoint box112 (2/5) (7/25) (113/400) (211/250) := by decide +kernel

end Borcea.ScaledDrift.InnerModerate
