import Borcea.EndpointSmallMarkGaussian
import Borcea.EndpointSmallMedianCentroid

namespace Borcea
open BorceaVariance

/-- In the larger median disk a strict violation forces angular moment at
least nine hundredths, independently of the degree above 148. -/
theorem EndpointViolation.hundredth_angular_moment_gt {m : ℕ} (hm : 148≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : a≤1/100) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    9/100 < (∑ j,(reciprocalFamily a ζ j).im^2)/(m:ℝ) := by
  let q := reciprocalFamily a ζ
  have hp := v.radius_pos
  have hmR : (148:ℝ)≤m := by exact_mod_cast hm
  have hm0 : 0<(m:ℝ) := by linarith
  have h4 : 4≤Real.log ((m:ℝ)+1) := by
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    rw [show (4:ℝ)=(4:ℕ)*1 by norm_num,Real.exp_nat_mul]
    nlinarith only [pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 4,hmR]
  have hI := v.inner_reciprocal_moment hm (by linarith) ζ hζ
  have hs := secondMoment_reciprocal_lt_one (by omega : 0<m) a ζ (fun j => by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj))
  have hl := Real.log_le_sub_one_of_pos (show 0<1+a^2 by positivity)
  have hm6 : 60000≤m := by
    exact_mod_cast (show (60000:ℝ)≤m by
      nlinarith only [hI,h4,mul_le_mul_of_nonneg_left hs.le hm0.le,
        mul_le_mul_of_nonneg_left hl hm0.le,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le ha 2) hm0.le])
  have hμ := v.median_small_reciprocal hm (by linarith) ζ hζ
  have hmb : ‖∑ j,q j‖ ≤ (12/100)*(m:ℝ) := by
    rw [sum_eq_card_mul_mean (by omega),norm_mul,Complex.norm_natCast]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hμ,ha] : ‖mean q‖≤12/100) hm0.le).trans_eq (mul_comm _ _)
  exact lt_of_not_ge (v.small_mark_low_angle_of_reciprocal_sum endpoint_gaussian_sector hm6 ha ζ hζ hmb)

end Borcea
