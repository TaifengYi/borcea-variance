import Borcea.EndpointInnerModeratePrices

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def box1 : Box := ⟨(43/250), (393/500), (167/10), (23/200)⟩
theorem price1 : Adjoint box1 0 (7/25) (2/5) (17/20) := by decide +kernel

def box2 : Box := ⟨(43/250), (651/2000), 17, (22/125)⟩
theorem price2 : Adjoint box2 (23/200) (7/25) (2/5) (17/20) := by decide +kernel

def box3 : Box := ⟨(651/2000), (479/1000), (169/10), (23/100)⟩
theorem price3 : Adjoint box3 (23/200) (7/25) (2/5) (17/20) := by decide +kernel

def box4 : Box := ⟨(479/1000), (393/500), (167/10), (23/100)⟩
theorem price4 : Adjoint box4 (23/200) (7/25) (2/5) (17/20) := by decide +kernel

def box5 : Box := ⟨(393/500), (7/5), (82/5), (23/100)⟩
theorem price5 : Direct box5 (7/25) := by decide +kernel

def box6 : Box := ⟨(43/250), (651/2000), 17, (22/125)⟩

def box7 : Box := ⟨(651/2000), (4023/10000), 17, (217/1000)⟩

def box8 : Box := ⟨(4023/10000), (843/2000), 17, (227/1000)⟩

def box9 : Box := ⟨(843/2000), (4407/10000), (169/10), (239/1000)⟩
theorem price9 : Adjoint box9 (23/100) (7/25) (2/5) (351/500) := by decide +kernel

def box10 : Box := ⟨(4407/10000), (4599/10000), 17, (31/125)⟩
theorem price10 : Adjoint box10 (23/100) (7/25) (17/50) (373/500) := by decide +kernel

def box11 : Box := ⟨(4599/10000), (479/1000), 17, (129/500)⟩
theorem price11 : Adjoint box11 (23/100) (7/25) (17/50) (391/500) := by decide +kernel

def box12 : Box := ⟨(4407/10000), (479/1000), 17, (129/500)⟩

def box13 : Box := ⟨(4407/10000), (479/1000), 17, (643/2500)⟩

def box14 : Box := ⟨(4407/10000), (479/1000), 17, (2531/10000)⟩

def box15 : Box := ⟨(4407/10000), (479/1000), (169/10), (28/125)⟩

def box16 : Box := ⟨(479/1000), (2587/5000), (169/10), (7/25)⟩
theorem price16 : Adjoint box16 (23/100) (7/25) (2/5) (199/250) := by decide +kernel

def box17 : Box := ⟨(2587/5000), (2779/5000), (169/10), (301/1000)⟩
theorem price17 : Adjoint box17 (23/100) (7/25) (2/5) (17/20) := by decide +kernel

def box18 : Box := ⟨(2779/5000), (2971/5000), 17, (3147/10000)⟩
theorem price18 : Adjoint box18 (23/100) (7/25) (3/10) (17/20) := by decide +kernel

def box19 : Box := ⟨(2779/5000), (2971/5000), (84/5), (307/1000)⟩
theorem price19 : Adjoint box19 (23/100) (3/10) (2/5) (17/20) := by decide +kernel

def box20 : Box := ⟨(2971/5000), (253/400), 17, (1/4)⟩
theorem price20 : Adjoint box20 (23/100) (7/25) (3/10) (17/20) := by decide +kernel

def box21 : Box := ⟨(2971/5000), (253/400), 17, (123/400)⟩
theorem price21 : Adjoint box21 (1/4) (7/25) (3/10) (17/20) := by decide +kernel

def box22 : Box := ⟨(2971/5000), (253/400), 17, (1647/5000)⟩
theorem price22 : Adjoint box22 (123/400) (7/25) (3/10) (17/20) := by decide +kernel

def box23 : Box := ⟨(2971/5000), (253/400), (84/5), (327/1000)⟩
theorem price23 : Adjoint box23 (23/100) (3/10) (2/5) (17/20) := by decide +kernel

def box24 : Box := ⟨(479/1000), (253/400), (84/5), (69/200)⟩

def box25 : Box := ⟨(253/400), (393/500), (167/10), (1/4)⟩
theorem price25 : Adjoint box25 (23/100) (7/25) (2/5) (17/20) := by decide +kernel

def box26 : Box := ⟨(253/400), (1773/2500), (169/10), (13/40)⟩
theorem price26 : Adjoint box26 (1/4) (7/25) (17/50) (17/20) := by decide +kernel

def box27 : Box := ⟨(253/400), (1629/2500), 17, (3369/10000)⟩
theorem price27 : Adjoint box27 (13/40) (7/25) (59/200) (17/20) := by decide +kernel

def box28 : Box := ⟨(1629/2500), (1677/2500), 17, (3469/10000)⟩
theorem price28 : Adjoint box28 (13/40) (7/25) (59/200) (17/20) := by decide +kernel

end Borcea.ScaledDrift.InnerModerate
