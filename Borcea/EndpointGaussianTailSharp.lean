import Borcea.LargeRadialClosureGaussianTail

namespace Borcea
open Set MeasureTheory

/-- A sharper allowance for the infinite Gaussian tail once the absolute
reciprocal second moment reaches one thousand. -/
theorem gaussian_tail_scaled (M Q : ℂ) {W : ℝ} (hw : 1000≤W)
    (hM : 0≤M.re) (hQ : (81/100)*W≤Q.re) {C : ℝ} (hC : 0≤C) (hV : Real.sqrt W+‖M‖ ≤ C*W) :
    (Real.sqrt W+‖M‖)*‖∫ u : ℝ in Ioi (9/50:ℝ),
      Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖ ≤ C*40/1000 := by
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  let h : ℝ := 9/50
  let d := W/40
  have hw0 : 0<W := by linarith
  have hd : 0<d := by dsimp [d]; positivity
  have hbound : (1000:ℝ) ≤ Real.exp (W/130) := by
    calc _ ≤ (27/10:ℝ)^7 := by norm_num
         _ ≤ (Real.exp 1)^7 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) _
         _ = _ := (Real.exp_nat_mul _ _).symm
         _ ≤ _ := Real.exp_le_exp.mpr (by norm_num; linarith)
  have he (u : ℝ) (hu : h<u) : ‖F u‖ ≤ (1/1000)*Real.exp (-d*u) := by
    have h0 : 0≤u := by dsimp only [h] at hu; linarith
    have hbase : u/40+1/130 ≤ (81/200)*u^2 := by
      dsimp only [h] at hu
      nlinarith only [hu,mul_nonneg (sub_nonneg.mpr hu.le) h0]
    have h := Complex.norm_exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
    change ‖F u‖ = _ at h
    rw [← Complex.ofReal_neg] at h
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h
    rw [h]
    apply (Real.exp_le_exp.mpr (show -u*M.re-u^2/2*Q.re ≤ -(W/130)+(-d*u) by
      dsimp only [d]; nlinarith only [mul_nonneg h0 hM,mul_le_mul_of_nonneg_left hQ (sq_nonneg u),
        mul_le_mul_of_nonneg_right hbase hw0.le])).trans
    rw [Real.exp_add,Real.exp_neg,inv_eq_one_div]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by norm_num) hbound) (Real.exp_pos _).le
  have hI := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) h).const_mul (1/1000:ℝ)
  have hi := MeasureTheory.norm_integral_le_of_norm_le hI (ae_restrict_of_forall_mem measurableSet_Ioi he)
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hd),neg_div_neg_eq] at hi
  have hsmall : Real.exp (-d*h) ≤ 1 := Real.exp_le_one_iff.mpr (by dsimp only [h]; linarith)
  apply (mul_le_mul hV hi (norm_nonneg _) (by positivity)).trans
  have hc := div_le_div_of_nonneg_right hsmall hd.le
  have hh := mul_le_mul_of_nonneg_left hc (show 0≤C*W*(1/1000) by positivity)
  dsimp only [d] at hh
  have heq : C*W*(1/1000)*(1/(W/40)) = C*40/1000 := by field_simp
  rw [heq] at hh
  dsimp only [d]; nlinarith only [hh]

theorem gaussian_tail_thousand (M Q : ℂ) {W : ℝ} (hw : 1000≤W)
    (hM : 0≤M.re) (hQ : (81/100)*W≤Q.re) (hV : Real.sqrt W+‖M‖ ≤ (435/1000)*W) :
    (Real.sqrt W+‖M‖)*‖∫ u : ℝ in Ioi (9/50:ℝ),
      Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)‖ ≤ 1/50 := by
  exact (gaussian_tail_scaled M Q hw hM hQ (by norm_num) hV).trans (by norm_num)

end Borcea