import Borcea.EndpointInterior300Prices

namespace Borcea.ScaledDrift.Interior300
open Borcea.ScaledDrift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def box201 : Box := ⟨(443/250), (943/500), (56/5), (173/250)⟩

def box202 : Box := ⟨(943/500), 2, (59/5), (86/125)⟩
theorem price202 : Direct box202 := by decide +kernel

def box203 : Box := ⟨(943/500), 2, (121/10), (321/500)⟩
theorem price203 : Direct box203 := by decide +kernel

def box204 : Box := ⟨(943/500), 2, (117/10), (81/125)⟩
theorem price204 : Direct box204 := by decide +kernel

def box205 : Box := ⟨(443/250), 2, (57/5), (11/20)⟩
theorem price205 : Direct box205 := by decide +kernel

def box206 : Box := ⟨(443/250), 2, 12, (309/500)⟩
theorem price206 : Direct box206 := by decide +kernel

def box207 : Box := ⟨(443/250), 2, (133/10), (557/1000)⟩

def box208 : Box := ⟨(443/250), 2, 11, (11/20)⟩
theorem price208 : Direct box208 := by decide +kernel

def box209 : Box := ⟨(443/250), 2, (117/10), (31/50)⟩
theorem price209 : Direct box209 := by decide +kernel

def box210 : Box := ⟨(443/250), 2, (129/10), (281/500)⟩

def box211 : Box := ⟨(443/250), 2, (107/10), (11/20)⟩
theorem price211 : Direct box211 := by decide +kernel

def box212 : Box := ⟨(443/250), 2, (121/10), (147/250)⟩
theorem price212 : Direct box212 := by decide +kernel

def box213 : Box := ⟨(443/250), 2, (119/10), (74/125)⟩
theorem price213 : Direct box213 := by decide +kernel

def box214 : Box := ⟨(443/250), 2, (52/5), (11/20)⟩
theorem price214 : Direct box214 := by decide +kernel

def box215 : Box := ⟨(443/250), (943/500), (111/10), (593/1000)⟩
theorem price215 : Direct box215 := by decide +kernel

def box216 : Box := ⟨(943/500), 2, (109/10), (5/8)⟩
theorem price216 : Direct box216 := by decide +kernel

def box217 : Box := ⟨(443/250), 2, (113/10), (309/500)⟩

def box218 : Box := ⟨(443/250), 2, (54/5), (329/500)⟩

def box219 : Box := ⟨(543/500), (1201/1000), (23/2), (359/1000)⟩
theorem price219 : Adjoint box219 (1/4) (3/2) (17/20) := by decide +kernel

def box220 : Box := ⟨(1201/1000), (263/200), (113/10), (399/1000)⟩
theorem price220 : Adjoint box220 (1/4) (3/2) (17/20) := by decide +kernel

def box221 : Box := ⟨(263/200), (343/250), (56/5), (421/1000)⟩
theorem price221 : Adjoint box221 (1/4) (3/2) (17/20) := by decide +kernel

def box222 : Box := ⟨(343/250), (1429/1000), (111/10), (221/500)⟩
theorem price222 : Direct box222 := by decide +kernel

def box223 : Box := ⟨(263/200), (1429/1000), (111/10), (221/500)⟩

def box224 : Box := ⟨(1429/1000), (1543/1000), (111/10), (477/1000)⟩
theorem price224 : Direct box224 := by decide +kernel

def box225 : Box := ⟨(1429/1000), (1543/1000), (56/5), (233/500)⟩
theorem price225 : Direct box225 := by decide +kernel

def box226 : Box := ⟨(1429/1000), (1543/1000), (54/5), (49/100)⟩

def box227 : Box := ⟨(1543/1000), (829/500), (109/10), (261/500)⟩
theorem price227 : Direct box227 := by decide +kernel

def box228 : Box := ⟨(1543/1000), (829/500), 11, (51/100)⟩
theorem price228 : Direct box228 := by decide +kernel

def box229 : Box := ⟨(829/500), (343/200), (54/5), (109/200)⟩
theorem price229 : Direct box229 := by decide +kernel

def box230 : Box := ⟨(343/200), (443/250), (107/10), (71/125)⟩
theorem price230 : Direct box230 := by decide +kernel

def box231 : Box := ⟨(829/500), (443/250), (109/10), (11/20)⟩
theorem price231 : Direct box231 := by decide +kernel

def box232 : Box := ⟨(1543/1000), (443/250), (52/5), (117/200)⟩

def box233 : Box := ⟨(443/250), (943/500), (53/5), (2/5)⟩
theorem price233 : Adjoint box233 (1/4) (29/20) (17/20) := by decide +kernel

def box234 : Box := ⟨(443/250), (1829/1000), (107/10), (587/1000)⟩
theorem price234 : Direct box234 := by decide +kernel

def box235 : Box := ⟨(1829/1000), (943/500), (53/5), (611/1000)⟩
theorem price235 : Direct box235 := by decide +kernel

def box236 : Box := ⟨(443/250), (943/500), (113/10), (573/1000)⟩

def box237 : Box := ⟨(443/250), (943/500), (107/10), (149/250)⟩
theorem price237 : Direct box237 := by decide +kernel

def box238 : Box := ⟨(943/500), 2, (52/5), (5/8)⟩
theorem price238 : Direct box238 := by decide +kernel

def box239 : Box := ⟨(943/500), 2, (111/10), (309/500)⟩

def box240 : Box := ⟨(943/500), 2, (21/2), (161/250)⟩
theorem price240 : Direct box240 := by decide +kernel

def box241 : Box := ⟨2, (29/10), (43/5), (23/100)⟩
theorem price241 : Adjoint box241 0 (3/2) (17/20) := by decide +kernel

def box242 : Box := ⟨2, (29/10), (43/5), (1/4)⟩
theorem price242 : Direct box242 := by decide +kernel

def box243 : Box := ⟨2, (29/10), 15, (501/1000)⟩
theorem price243 : Direct box243 := by decide +kernel

def box244 : Box := ⟨2, (29/10), (43/5), (2/5)⟩
theorem price244 : Direct box244 := by decide +kernel

def box245 : Box := ⟨2, (49/20), (59/5), (667/1000)⟩
theorem price245 : Direct box245 := by decide +kernel

def box246 : Box := ⟨2, (89/40), (57/5), (701/1000)⟩
theorem price246 : Direct box246 := by decide +kernel

def box247 : Box := ⟨2, (89/40), (54/5), (7/10)⟩
theorem price247 : Direct box247 := by decide +kernel

def box248 : Box := ⟨2, (89/40), (117/10), (727/1000)⟩
theorem price248 : Direct box248 := by decide +kernel

def box249 : Box := ⟨2, (89/40), (103/10), (11/20)⟩
theorem price249 : Direct box249 := by decide +kernel

def box250 : Box := ⟨2, (89/40), (107/10), (7/10)⟩
theorem price250 : Direct box250 := by decide +kernel

end Borcea.ScaledDrift.Interior300
