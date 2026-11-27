import Borcea.EndpointInnerAngularCubic
import Borcea.EndpointRetainedSignedPrefix

namespace Borcea
open BorceaVariance

/-- The real cubic moment can be eliminated from the angular constraint
and the signed logarithmic phase simultaneously. -/
theorem inner_eliminated_cubic_phase {a s r U κ t : ℝ} (ha : 0≤a)
    (hr : 0<r) (hk : |κ|≤1)
    (hu : U≤2*(1+a)*r)
    (hq : U^2≤r*(2+a^2/2)*U+a*r*(κ-a*r-1+1/s)/2) :
    r*t*(1-(2+a^2/4+a^3/2)*t)+(1/2-a*(1/s-1)/4)*t^2-
      a*t^2*|t/3-1/4| ≤ r*t+(1/2-U)*t^2+(a/3)*κ*t^3 := by
  have green : U≤(2+a^2/4+a^3/2)*r+a*(κ-1+1/s)/4 := by
    apply (mul_le_mul_iff_right₀ hr).mp
    nlinarith only [sq_nonneg (U-2*r),hq,
      mul_le_mul_of_nonneg_left hu (mul_nonneg hr.le (sq_nonneg a))]
  have H : -|t/3-1/4|≤(t/3-1/4)*κ := by
    have hb := mul_le_mul_of_nonneg_left hk (abs_nonneg (t/3-1/4))
    rw [←abs_mul, mul_one] at hb
    exact (neg_le_neg hb).trans (neg_abs_le _)
  nlinarith only [mul_le_mul_of_nonneg_right green (sq_nonneg t),
    mul_le_mul_of_nonneg_left H (mul_nonneg ha (sq_nonneg t))]

/-- A covariance estimate removes the normalized second complex moment
from the coefficient of the signed remainder. -/
theorem inner_eliminated_modulus {s c u b : ℝ} (hs : 0<s) (hs1 : s≤1)
    (hc : 0≤c) (hc1 : c≤1) (hu : 0≤u) (hb : 0≤b) :
    c+u*(b*c+Real.sqrt (1-s*c^2)) ≤
    (1+u*b)*((1+s)/(2*s))+u^2/2 := by
  let R := Real.sqrt s
  let T := (1+u*b)/R
  let x := c*R
  let y := Real.sqrt (1-s*c^2)
  have hr : 0<R := Real.sqrt_pos.mpr hs
  have hr₂ : R^2=s := Real.sq_sqrt hs.le
  have hr1 : R≤1 := (Real.sqrt_le_left (by norm_num : (0:ℝ)≤1)).mpr (by simpa using hs1)
  have hu' := mul_nonneg hu hb
  have hT : 1≤T := (one_le_div hr).mpr (by linarith only [hr1,hu'])
  have hTR : T*R=1+u*b := div_mul_cancel₀ _ hr.ne'
  have hy : y^2=1-s*c^2 := Real.sq_sqrt (by
    have hp := mul_le_mul hs1 (pow_le_one₀ hc hc1 (n:=2)) (sq_nonneg c) (by norm_num : (0:ℝ)≤1)
    linarith)
  have hunit : x^2+y^2=1 := by dsimp only [x];nlinarith only [hy,congrArg (fun v=>c^2*v) hr₂]
  have hlinear : T*x+u*y≤T+u^2/2 := by
    apply le_of_pow_le_pow_left₀ (by decide : 2≠0) (by nlinarith only [hT,sq_nonneg u])
    nlinarith only [sq_nonneg (u*x-T*y),congrArg (fun v=>(T^2+u^2)*v) hunit,
      mul_le_mul_of_nonneg_right hT (sq_nonneg u),sq_nonneg (u^2)]
  have hTupper : T≤(1+u*b)*((1+s)/(2*s)) := by
    apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num : (0:ℝ)<2) hs)).mp
    rw [mul_assoc, div_mul_cancel₀ _ (by positivity : (2:ℝ)*s≠0)]
    have h := mul_le_mul_of_nonneg_left (sq_nonneg (R-1)) (by linarith only [hu'] : 0≤1+u*b)
    nlinarith only [h,congrArg (fun v=>T*v) hr₂,congrArg (fun v=>R*v) hTR,
      congrArg (fun v=>(1+u*b)*v) hr₂]
  have hx : T*x=(1+u*b)*c := by dsimp only [x];linear_combination c*hTR
  change c+u*(b*c+y)≤_
  nlinarith only [hlinear,hTupper,hx]

end Borcea
