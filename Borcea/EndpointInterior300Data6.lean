import Borcea.EndpointInterior300Prices

namespace Borcea.ScaledDrift.Interior300
open Borcea.ScaledDrift
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def box251 : Box := ⟨2, (89/40), (127/10), (643/1000)⟩

def box252 : Box := ⟨2, (89/40), (123/10), (163/250)⟩

def box253 : Box := ⟨2, (89/40), (49/5), (11/20)⟩
theorem price253 : Direct box253 := by decide +kernel

def box254 : Box := ⟨2, (89/40), 11, (7/10)⟩
theorem price254 : Direct box254 := by decide +kernel

def box255 : Box := ⟨2, (89/40), (107/10), (7/10)⟩
theorem price255 : Direct box255 := by decide +kernel

def box256 : Box := ⟨2, (89/40), (119/10), (331/500)⟩

def box257 : Box := ⟨2, (89/40), (23/2), (337/500)⟩

def box258 : Box := ⟨(89/40), (49/20), (21/2), (367/500)⟩
theorem price258 : Direct box258 := by decide +kernel

def box259 : Box := ⟨(89/40), (49/20), (101/10), (767/1000)⟩
theorem price259 : Direct box259 := by decide +kernel

def box260 : Box := ⟨(89/40), (49/20), (48/5), (7/10)⟩
theorem price260 : Direct box260 := by decide +kernel

def box261 : Box := ⟨(89/40), (49/20), (57/5), (761/1000)⟩
theorem price261 : Direct box261 := by decide +kernel

def box262 : Box := ⟨(89/40), (49/20), (111/10), (769/1000)⟩
theorem price262 : Direct box262 := by decide +kernel

def box263 : Box := ⟨2, (89/40), (97/10), (11/20)⟩
theorem price263 : Direct box263 := by decide +kernel

def box264 : Box := ⟨2, (89/40), (52/5), (5/8)⟩
theorem price264 : Direct box264 := by decide +kernel

def box265 : Box := ⟨2, (89/40), (107/10), (7/10)⟩
theorem price265 : Direct box265 := by decide +kernel

def box266 : Box := ⟨2, (89/40), (51/5), (5/8)⟩
theorem price266 : Direct box266 := by decide +kernel

def box267 : Box := ⟨2, (2113/1000), (53/5), (337/500)⟩
theorem price267 : Direct box267 := by decide +kernel

def box268 : Box := ⟨(2113/1000), (89/40), (52/5), (7/10)⟩
theorem price268 : Direct box268 := by decide +kernel

def box269 : Box := ⟨2, (89/40), (111/10), (86/125)⟩

def box270 : Box := ⟨2, (89/40), (54/5), (697/1000)⟩

def box271 : Box := ⟨(89/40), (49/20), (47/5), (7/10)⟩
theorem price271 : Direct box271 := by decide +kernel

def box272 : Box := ⟨(89/40), (49/20), (107/10), (393/500)⟩
theorem price272 : Direct box272 := by decide +kernel

def box273 : Box := ⟨(89/40), (49/20), (52/5), (31/40)⟩
theorem price273 : Direct box273 := by decide +kernel

def box274 : Box := ⟨(89/40), (49/20), (54/5), (767/1000)⟩

def box275 : Box := ⟨(89/40), (49/20), (57/5), (727/1000)⟩

def box276 : Box := ⟨(49/20), (29/10), (57/5), (667/1000)⟩
theorem price276 : Direct box276 := by decide +kernel

def box277 : Box := ⟨(49/20), (29/10), (91/10), (801/1000)⟩
theorem price277 : Direct box277 := by decide +kernel

def box278 : Box := ⟨(49/20), (29/10), (44/5), (7/10)⟩
theorem price278 : Direct box278 := by decide +kernel

def box279 : Box := ⟨(49/20), (29/10), (101/10), (817/1000)⟩
theorem price279 : Direct box279 := by decide +kernel

def box280 : Box := ⟨(49/20), (29/10), (49/5), (417/500)⟩
theorem price280 : Direct box280 := by decide +kernel

def box281 : Box := ⟨(49/20), (29/10), (49/5), (417/500)⟩

def box282 : Box := ⟨(29/10), (77/20), (81/10), (417/500)⟩
theorem price282 : Direct box282 := by decide +kernel

def box283 : Box := ⟨(77/20), (24/5), (38/5), (417/500)⟩
theorem price283 : Direct box283 := by decide +kernel

end Borcea.ScaledDrift.Interior300
