import Borcea.EndpointSmallMassGrid

namespace Borcea.CompactLog
open SmallMassGrid

def phase (T C p L x y : ℚ) := L*x^2+T*(min (x*(1-x)) (y*(1-y))*(p-C*y))
def step (T C p L : ℚ) (j : ℕ) :=
  ((2*j+1:ℕ):ℚ)/(2*128^2)*negExp (phase T C p L (node j) (node (j+1)))
def price (A T U C p L : ℚ) :=
  A + 1/500 + U/(1-A)*(∑j ∈ Finset.range 128, step T C p L j)

set_option maxHeartbeats 0
set_option maxRecDepth 100000

theorem cell_0_59 : price (109/1000) 59 68 (46/1000) (23/100) 6 < 9/10 := by decide +kernel

theorem cell_0_68 : price (122/1000) 68 85 (53/1000) (23/100) 6 < 9/10 := by decide +kernel

theorem cell_0_85 : price (144/1000) 85 119 (66/1000) (23/100) 6 < 9/10 := by decide +kernel

theorem cell_0_119 : price (186/1000) 119 199 (94/1000) (23/100) 6 < 9/10 := by decide +kernel

theorem cell_0_199 : price (200/1000) 199 542 (105/1000) (23/100) 6 < 9/10 := by decide +kernel

theorem cell_0_542 : price (200/1000) 542 1200 (105/1000) (23/100) 6 < 9/10 := by decide +kernel

theorem cell_1_59 : price (128/1000) 59 94 (57/1000) (7/20) (15/4) < 9/10 := by decide +kernel

theorem cell_1_94 : price (179/1000) 94 183 (89/1000) (7/20) (15/4) < 9/10 := by decide +kernel

theorem cell_1_183 : price (200/1000) 183 461 (105/1000) (7/20) (15/4) < 9/10 := by decide +kernel

theorem cell_1_461 : price (200/1000) 461 1200 (105/1000) (7/20) (15/4) < 9/10 := by decide +kernel

theorem outer_lower₁ : price (26/100) 540 1150 (159/1000) (1/6) 9 < 9/10 := by decide +kernel
theorem outer_lower₂ : price (26/100) 1150 2700 (159/1000) (1/6) 9 < 9/10 := by decide +kernel
theorem outer_upper : price (3/10) 540 2700 (205/1000) (7/20) 9 < 9/10 := by decide +kernel

end Borcea.CompactLog
