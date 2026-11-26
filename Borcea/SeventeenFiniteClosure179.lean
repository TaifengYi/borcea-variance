import Borcea.SeventeenFiniteClosure179Low
import Borcea.SeventeenFiniteClosure179High
import Borcea.SeventeenFiniteClosureProductBounds

namespace Borcea.FiniteExclusions.CentroidCover
open BorceaVariance

theorem degree179_bound {p : ℝ} (hp : 17/10 ≤ p) : DegreeBound 179 p := by
  have hlog : (259/50:ℝ) ≤ Real.log 179 := by
    have h := Real.le_log_one_add_of_nonneg (by norm_num : 0 ≤ (51/128:ℝ))
    rw [show (179:ℝ) = 2^7*(1+51/128) by norm_num,Real.log_mul (by norm_num) (by norm_num),Real.log_pow]
    norm_num at h ⊢
    linarith [Real.log_two_gt_d9]
  apply degreeBound_of_product_pair (m:=178) degrees179to179Low degrees179to179High
    degrees179to179LowTree degrees179to179HighTree 4 (by decide) (63/20)
    (by rw [show (2:ℚ)⁻¹^4 = 1/16 by norm_num]; exact degrees179to179Low_accepted) degrees179to179High_accepted
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by norm_num [degrees179to179Low]; exact hlog)
    (by norm_num [degrees179to179High]; exact hlog)
    (by norm_num [finiteRadius1710]) (5/2) (by norm_num) (by norm_num)
    (by norm_num [degrees179to179Low]) (by norm_num [degrees179to179High]) hp

end Borcea.FiniteExclusions.CentroidCover
