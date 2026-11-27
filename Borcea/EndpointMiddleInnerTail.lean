import Borcea.EndpointMiddleShortTail
import Borcea.LargeAngularClosure
import Borcea.LargeRadialClosureGaussian

namespace Borcea
open BorceaVariance

theorem endpoint_gaussian_linear_tail {W a h : ℝ} (hw : 0 < W) (ha : 0 < a) (hah : a ≤ h) :
    (∫ u in a..h, Real.exp (-u^2*W/4)) ≤ 2*Real.exp (-a^2*W/4)/(a*W) := by
  let d := a*W/2
  let c := a^2*W/4
  have hd : 0<d := by dsimp [d]; positivity
  let f (u : ℝ) := Real.exp (c-d*u)
  have hcmp := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) hah
    (f:=fun u : ℝ => Real.exp (-u^2*W/4)) (g:=f)
    ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-u^2*W/4))).intervalIntegrable a h)
    ((by dsimp [f]; fun_prop : Continuous f).intervalIntegrable a h) (fun u _ => by
      apply Real.exp_le_exp.mpr
      dsimp [c,d]
      nlinarith only [mul_nonneg hw.le (sq_nonneg (u-a))])
  apply hcmp.trans
  let G (u : ℝ) := -Real.exp (c-d*u)/d
  have deriv (u : ℝ) : HasDerivAt G (f u) u := by
    have du := (((hasDerivAt_id u).const_mul d).const_sub c).exp.neg.div_const d
    convert du using 1 <;> first | rfl | (dsimp [G,f]; field_simp <;> ring)
  dsimp only [G] at deriv
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => deriv u)
    ((show Continuous f by dsimp [f]; fun_prop).intervalIntegrable _ _)]
  rw [show c-d*a= -a^2*W/4 by dsimp [c,d]; ring]
  have he : -Real.exp (c-d*h)/d ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.exp_pos _).le) hd.le
  have heq : Real.exp (-a^2*W/4)/d = 2*Real.exp (-a^2*W/4)/(a*W) := by dsimp [d]; ring
  rw [← heq,show -Real.exp (-a^2*W/4)/d = -(Real.exp (-a^2*W/4)/d) by ring,sub_neg_eq_add]
  linarith only [he]

private theorem small_tail_scalar {a W n : ℝ} (ha : 0 < a) (hn : 0 < n) (hW : W ≤ n)
    (hm : 100 ≤ Real.log n) (hcut : 2*(Real.log n-1) ≤ a^2*W) :
    Real.exp (-a^2*W/4) ≤ a/8 := by
  have he : n*(Real.exp (-a^2*W/4))^2 ≤ 3 := by
    rw [sq,←Real.exp_add,← Real.exp_log hn,← Real.exp_add]
    apply (Real.exp_le_exp.mpr (show Real.log n+(-a^2*W/4 + -a^2*W/4) ≤ 1 by linarith)).trans
    linarith [Real.exp_one_lt_d9]
  have hsize : 192 ≤ n*a^2 := by linarith only [hcut,hm,mul_le_mul_of_nonneg_left hW (sq_nonneg a)]
  apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by positivity) (by decide : (2:ℕ)≠0)).mp
  apply (mul_le_mul_iff_right₀ hn).mp
  nlinarith only [he,hsize]

/-- On the part of the local Gaussian interval beyond a small mark, the
derivative-product threshold supplies the exponential factor needed for
the full primitive. -/
theorem small_mark_local_tail {a W n V : ℝ} (ha : 0 < a) (hah : a ≤ 9/50)
    (hW : 0 < W) (hn : 0 < n) (hWn : W ≤ n) (hlog : 100 ≤ Real.log n)
    (hcut : 2*(Real.log n-1) ≤ a^2*W) (hV : V ≤ W/5)
    (B : ℝ → ℂ) (hb : ∀ u, a ≤ u → u ≤ 9/50 → ‖B u‖ ≤ Real.exp (-u^2*W/4)) :
    V*‖∫ u : ℝ in (9/50:ℝ)..a, B u‖ ≤ 1/20 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ:=MeasureTheory.volume)
    (g := fun u : ℝ => Real.exp (-u^2*W/4)) hah
    (Filter.Eventually.of_forall (fun u hu => hb u hu.1.le hu.2))
    ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-u^2*W/4))).intervalIntegrable _ _)
  have hg := h.trans (endpoint_gaussian_linear_tail hW ha hah)
  rw [intervalIntegral.integral_symm,norm_neg]
  apply (mul_le_mul hV hg (norm_nonneg _) (by positivity : 0≤W/5)).trans
  have hsmall := small_tail_scalar ha hn hWn hlog hcut
  rw [←mul_div_assoc,div_le_iff₀ (mul_pos ha hW)]
  nlinarith only [mul_le_mul_of_nonneg_left hsmall hW.le]

/-- A weaker tail allowance suffices when the angular estimate yields a
smaller reciprocal centroid. -/
theorem small_mark_local_tail_tenth_log {a W n V : ℝ} (ha : 0 < a) (hah : a ≤ 9/50)
    (hW : 0 < W) (hn : 0 < n) (hWn : W ≤ n) (hlog : 10 ≤ Real.log n)
    (hcut : 2*(Real.log n-1) ≤ a^2*W) (hV : V ≤ W/5)
    (B : ℝ → ℂ) (hb : ∀ u, a ≤ u → u ≤ 9/50 → ‖B u‖ ≤ Real.exp (-u^2*W/4)) :
    V*‖∫ u : ℝ in (9/50:ℝ)..a, B u‖ ≤ 1/5 := by
  have he : n*(Real.exp (-a^2*W/4))^2 ≤ 3 := by
    rw [sq,←Real.exp_add,← Real.exp_log hn,← Real.exp_add]
    apply (Real.exp_le_exp.mpr (show Real.log n+(-a^2*W/4 + -a^2*W/4)≤1 by linarith)).trans
    linarith [Real.exp_one_lt_d9]
  have hsmall : Real.exp (-a^2*W/4) ≤ a/2 := by
    apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by positivity) (by decide : (2:ℕ)≠0)).mp
    apply (mul_le_mul_iff_right₀ hn).mp
    nlinarith only [he,hlog,hcut,mul_le_mul_of_nonneg_left hWn (sq_nonneg a)]
  have h := intervalIntegral.norm_integral_le_of_norm_le (μ:=MeasureTheory.volume)
    (g:=fun u : ℝ => Real.exp (-u^2*W/4)) hah
    (Filter.Eventually.of_forall (fun u hu => hb u hu.1.le hu.2))
    ((by fun_prop : Continuous (fun u : ℝ => Real.exp (-u^2*W/4))).intervalIntegrable _ _)
  rw [intervalIntegral.integral_symm,norm_neg]
  apply (mul_le_mul hV (h.trans (endpoint_gaussian_linear_tail hW ha hah)) (norm_nonneg _) (by positivity : 0≤W/5)).trans
  rw [←mul_div_assoc,div_le_iff₀ (mul_pos ha hW)]
  nlinarith only [mul_le_mul_of_nonneg_left hsmall hW.le]

end Borcea
