import Borcea.EndpointMiddleSignedIntegral

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- The negative quadratic term absorbs a linear drift deficit of three
tenths after rescaling the ray by the square root of the second moment. -/
theorem middle_curved_short_integral {m : ℕ} (q : Fin m → ℂ) (hq : ∀j, ‖q j‖≤1)
    {b W R : ℝ} (hb : 0≤b) (hb1 : b≤1/4) (hW : ∑j,‖q j‖^2=W)
    (hR : ∑j,(q j).re=R) (hJ : (∑j,(q j).im^2)≤23/100*W)
    (hw : 0<W) (hd : 9/10*Real.sqrt W≤R-2) :
    (∫u in (0:ℝ)..b,u*directMajorant q u 1)≤23/25 := by
  let X := Real.sqrt W
  have hx : 0<X := Real.sqrt_pos.mpr hw
  have hxx : X^2=W := Real.sq_sqrt hw.le
  have he : Real.exp (3/16:ℝ)≤16/13 := by
    exact (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num : (3/16:ℝ)<1)).trans_eq (by norm_num)
  have hh := intervalIntegral.integral_mono_on (μ:=volume) hb
    ((by unfold directMajorant; fun_prop : Continuous (fun u : ℝ => u*directMajorant q u 1)).intervalIntegrable 0 b)
    ((by fun_prop : Continuous (fun u : ℝ => (W*(16/13))*(u*Real.exp (-(6/5*X)*u)))).intervalIntegrable 0 b)
    (by intro u hu
        have h := middle_signed_curved_majorant q hq hu.1 (hu.2.trans hb1) hW hR hJ (k:=3/25)
          (by linarith only [hu.2,hb1])
        have hu' : -(R-2)*u-3/25*W*u^2 ≤ 3/16+ (-(6/5*X)*u) := by
          change 9/10*X≤R-2 at hd
          nlinarith only [mul_le_mul_of_nonneg_right hd hu.1,
            sq_nonneg (X*u-5/4),congrArg (fun x : ℝ => x*u^2) hxx]
        have e := Real.exp_le_exp.mpr hu'
        rw [Real.exp_add] at e
        have e' := e.trans (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _))
        nlinarith only [mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left e' hw.le)) hu.1])
  rw [intervalIntegral.integral_const_mul] at hh
  have hi := integral_linear_exp (h:=0) (a:=b) hb (show 0<6/5*X by positivity)
  simp only [zero_div,zero_add,mul_zero,Real.exp_zero,mul_one] at hi
  apply (hh.trans (mul_le_mul_of_nonneg_left hi (by positivity))).trans
  rw [mul_one_div,div_le_iff₀ (sq_pos_of_pos (by positivity))]
  nlinarith only [hxx,hw.le]

end Borcea
