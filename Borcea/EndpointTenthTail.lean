import Borcea.EndpointMiddleInnerTail

namespace Borcea

/-- The logarithmic product at the marked root controls the part of the
Gaussian comparison integral lying beyond a small marked radius. -/
theorem tenth_short_tail {a W n V : ℝ} (ha : 0<a) (hh : a≤9/50) (hw : 0<W)
    (hn : 0<n) (hWn : W≤n) (hlog : 6≤Real.log n)
    (hcut : 2*(Real.log n-1)≤a^2*W) (hV : V≤33/100*W) (B : ℝ → ℂ)
    (hb : ∀ u, a≤u → u≤9/50 → ‖B u‖≤Real.exp (-(32/100)*u^2*W)) :
    V*‖∫ u in (9/50:ℝ)..a,B u‖≤1/5 := by
  have hmass : 10≤a^2*W := by linarith
  have hmajor (u : ℝ) (ha' : a≤u) (hh' : u≤9/50) :
      ‖(2:ℂ)*B u‖ ≤ Real.exp (-u^2*W/4) := by
    have hX := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha.le ha' 2) hw.le
    have htwo : (2:ℝ)≤Real.exp (7/100*u^2*W) := by
      rw [←Real.log_le_iff_le_exp (by norm_num)]
      linarith only [hX,hmass,Real.log_two_lt_d9]
    rw [norm_mul,Complex.norm_ofNat]
    apply (mul_le_mul htwo (hb u ha' hh') (norm_nonneg _) (Real.exp_pos _).le).trans_eq
    rw [←Real.exp_add]; congr 1; ring
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ:=MeasureTheory.volume)
    (g:=fun u : ℝ => Real.exp (-u^2*W/4)) hh
    (Filter.Eventually.of_forall (fun u hu => hmajor u hu.1.le hu.2))
    ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-u^2*W/4))).intervalIntegrable _ _)
  have hi := h.trans (endpoint_gaussian_linear_tail hw ha hh)
  rw [intervalIntegral.integral_const_mul,norm_mul,Complex.norm_ofNat] at hi
  have hE : n*(Real.exp (-a^2*W/4))^2≤3 := by
    rw [sq,←Real.exp_add,←Real.exp_log hn,←Real.exp_add]
    exact (Real.exp_le_exp.mpr (show Real.log n+(-a^2*W/4+-a^2*W/4)≤1 by linarith)).trans Real.exp_one_lt_three.le
  have hsize := hmass.trans (mul_le_mul_of_nonneg_left hWn (sq_nonneg a))
  have hsmall : Real.exp (-a^2*W/4)≤55/100*a := by
    apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by positivity) (by decide : (2:ℕ)≠0)).mp
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith only [hE,hsize]
  have hden : 0<a*W := mul_pos ha hw
  have hnorm := (le_div_iff₀ hden).mp hi
  have hr : ‖∫ u in a..(9/50:ℝ), B u‖*W ≤ 55/100 := by
    apply (mul_le_mul_iff_left₀ ha).mp
    nlinarith only [hnorm,hsmall]
  rw [intervalIntegral.integral_symm,norm_neg]
  nlinarith only [mul_le_mul_of_nonneg_right hV (norm_nonneg (∫ u in a..(9/50:ℝ),B u)),hr]

end Borcea
