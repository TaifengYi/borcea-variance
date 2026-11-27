import Borcea.EndpointInnerModeratePrices

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def box29 : Box := ⟨(253/400), (1677/2500), 17, (43/125)⟩

def box30 : Box := ⟨(253/400), (1677/2500), (169/10), (1673/5000)⟩
theorem price30 : Adjoint box30 (13/40) (59/200) (31/100) (17/20) := by decide +kernel

def box31 : Box := ⟨(1677/2500), (69/100), 17, (3549/10000)⟩
theorem price31 : Adjoint box31 (13/40) (7/25) (23/80) (17/20) := by decide +kernel

def box32 : Box := ⟨(1677/2500), (69/100), 17, (139/400)⟩
theorem price32 : Adjoint box32 (13/40) (23/80) (59/200) (17/20) := by decide +kernel

def box33 : Box := ⟨(1677/2500), (69/100), (169/10), (89/250)⟩

def box34 : Box := ⟨(1677/2500), (69/100), (169/10), (1721/5000)⟩
theorem price34 : Adjoint box34 (13/40) (59/200) (31/100) (17/20) := by decide +kernel

def box35 : Box := ⟨(69/100), (1773/2500), 17, (29/80)⟩
theorem price35 : Adjoint box35 (13/40) (7/25) (23/80) (17/20) := by decide +kernel

def box36 : Box := ⟨(69/100), (1773/2500), 17, (3619/10000)⟩

def box37 : Box := ⟨(69/100), (1773/2500), 17, (3571/10000)⟩
theorem price37 : Adjoint box37 (13/40) (23/80) (59/200) (17/20) := by decide +kernel

def box38 : Box := ⟨(69/100), (1773/2500), (169/10), (1769/5000)⟩
theorem price38 : Adjoint box38 (13/40) (59/200) (31/100) (17/20) := by decide +kernel

def box39 : Box := ⟨(253/400), (1773/2500), (169/10), (3437/10000)⟩
theorem price39 : Adjoint box39 (13/40) (31/100) (17/50) (17/20) := by decide +kernel

def box40 : Box := ⟨(253/400), (1773/2500), (84/5), (333/1000)⟩
theorem price40 : Adjoint box40 (1/4) (17/50) (2/5) (17/20) := by decide +kernel

def box41 : Box := ⟨(253/400), (1773/2500), (84/5), (193/500)⟩

def box42 : Box := ⟨(1773/2500), (393/500), (84/5), (5/16)⟩
theorem price42 : Adjoint box42 (1/4) (7/25) (17/50) (17/20) := by decide +kernel

def box43 : Box := ⟨(1773/2500), (393/500), (84/5), (1719/5000)⟩
theorem price43 : Adjoint box43 (5/16) (7/25) (17/50) (17/20) := by decide +kernel

def box44 : Box := ⟨(1773/2500), (1869/2500), (169/10), (1797/5000)⟩
theorem price44 : Adjoint box44 (1719/5000) (7/25) (3/10) (17/20) := by decide +kernel

def box45 : Box := ⟨(1773/2500), (1821/2500), (171/10), (923/2500)⟩
theorem price45 : Adjoint box45 (1797/5000) (7/25) (57/200) (17/20) := by decide +kernel

def box46 : Box := ⟨(1773/2500), (1821/2500), (171/10), (3639/10000)⟩
theorem price46 : Adjoint box46 (1797/5000) (57/200) (29/100) (17/20) := by decide +kernel

def box47 : Box := ⟨(1821/2500), (1869/2500), 17, (3/8)⟩
theorem price47 : Adjoint box47 (1797/5000) (7/25) (29/100) (17/20) := by decide +kernel

def box48 : Box := ⟨(1773/2500), (1821/2500), 17, (1811/5000)⟩
theorem price48 : Adjoint box48 (1797/5000) (29/100) (3/10) (17/20) := by decide +kernel

def box49 : Box := ⟨(1821/2500), (1869/2500), 17, (3717/10000)⟩
theorem price49 : Adjoint box49 (1797/5000) (29/100) (3/10) (17/20) := by decide +kernel

def box50 : Box := ⟨(1773/2500), (1869/2500), 17, (363/1000)⟩
theorem price50 : Adjoint box50 (1719/5000) (3/10) (31/100) (17/20) := by decide +kernel

def box51 : Box := ⟨(1773/2500), (1869/2500), (169/10), (3607/10000)⟩
theorem price51 : Adjoint box51 (1719/5000) (31/100) (17/50) (17/20) := by decide +kernel

def box52 : Box := ⟨(1869/2500), (393/500), (84/5), (3/8)⟩
theorem price52 : Adjoint box52 (1719/5000) (7/25) (17/50) (17/20) := by decide +kernel

def box53 : Box := ⟨(1773/2500), (1821/2500), (169/10), (937/2500)⟩

def box54 : Box := ⟨(1821/2500), (1869/2500), (171/10), (3773/10000)⟩
theorem price54 : Adjoint box54 (3/8) (7/25) (1419/5000) (17/20) := by decide +kernel

def box55 : Box := ⟨(1821/2500), (1869/2500), (171/10), (933/2500)⟩

def box56 : Box := ⟨(1821/2500), (1869/2500), 17, (931/2500)⟩

end Borcea.ScaledDrift.InnerModerate
