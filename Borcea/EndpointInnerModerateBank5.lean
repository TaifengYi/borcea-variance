import Borcea.EndpointInnerModeratePrices

namespace Borcea.ScaledDrift.InnerModerate
open BorceaVariance
set_option maxHeartbeats 0
set_option maxRecDepth 80000

def box141 : Box := ⟨(2157/2500), (2253/2500), 17, (409/1000)⟩

def box142 : Box := ⟨(2157/2500), (2253/2500), (171/10), (4073/10000)⟩

def box143 : Box := ⟨(2157/2500), (2253/2500), (169/10), (163/400)⟩

def box144 : Box := ⟨(2157/2500), (2253/2500), (169/10), (989/2500)⟩

def box145 : Box := ⟨(2253/2500), (1879/2000), (167/10), (4173/10000)⟩
theorem price145 : Adjoint box145 (2047/5000) (3/10) (7/20) (17/20) := by decide +kernel

def box146 : Box := ⟨(393/500), (1879/2000), (167/10), (4163/10000)⟩

def box147 : Box := ⟨(393/500), (2157/2500), (167/10), (3827/10000)⟩

def box148 : Box := ⟨(2157/2500), (2253/2500), (167/10), (3997/10000)⟩

def box149 : Box := ⟨(2253/2500), (1879/2000), (83/5), (262/625)⟩
theorem price149 : Adjoint box149 (2/5) (7/20) (2/5) (17/20) := by decide +kernel

def box150 : Box := ⟨(1879/2000), (1093/1000), (187/10), (4071/10000)⟩
theorem price150 : Adjoint box150 (3/8) (7/25) (3/10) (17/20) := by decide +kernel

def box151 : Box := ⟨(1879/2000), (1093/1000), (33/2), (4063/10000)⟩
theorem price151 : Adjoint box151 (3/8) (3/10) (2/5) (17/20) := by decide +kernel

def box152 : Box := ⟨(1879/2000), (1093/1000), (33/2), (4219/10000)⟩
theorem price152 : Adjoint box152 (4063/10000) (3/10) (2/5) (17/20) := by decide +kernel

def box153 : Box := ⟨(1879/2000), (1093/1000), (33/2), (2147/5000)⟩
theorem price153 : Adjoint box153 (4219/10000) (3/10) (2/5) (17/20) := by decide +kernel

def box154 : Box := ⟨(1093/1000), (7/5), (82/5), (4351/10000)⟩
theorem price154 : Adjoint box154 (3/8) (7/25) (2/5) (17/20) := by decide +kernel

def box155 : Box := ⟨(393/500), (7/5), (82/5), (171/400)⟩

def box156 : Box := ⟨(7/5), 2, (209/10), (467/1000)⟩
theorem price156 : Direct box156 (7/25) := by decide +kernel

def box157 : Box := ⟨2, (1243/500), (299/10), (467/1000)⟩
theorem price157 : Direct box157 (7/25) := by decide +kernel

def box158 : Box := ⟨(43/250), (1243/500), (79/5), (21/50)⟩

def box159 : Box := ⟨(1243/500), (24/5), (186/5), (467/1000)⟩
theorem price159 : Direct box159 (7/25) := by decide +kernel

end Borcea.ScaledDrift.InnerModerate
