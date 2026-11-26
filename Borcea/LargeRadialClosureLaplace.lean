import Borcea.ExteriorGaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RealDeriv

namespace Borcea

private theorem poly_exp_moment {T : ℝ} (hT : 0≤T) :
    (∫ t : ℝ in 0..T, (1+t^2)*Real.exp (-t)) ≤ 3 := by
  let F (t : ℝ) := -(t^2+2*t+3)*Real.exp (-t)
  have hd (t : ℝ) : HasDerivAt F ((1+t^2)*Real.exp (-t)) t := by
    have h1 := (((((hasDerivAt_id t).pow 2).add ((hasDerivAt_id t).const_mul 2)).add_const 3)).neg
    have h2 := (hasDerivAt_id t).neg.exp
    convert h1.mul h2 using 1 <;> first | rfl | (dsimp [F]; ring)
  have hcont : Continuous (fun t : ℝ => (1+t^2)*Real.exp (-t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hcont.intervalIntegrable _ _)]
  dsimp [F]; norm_num
  nlinarith only [mul_nonneg (show 0≤T^2+2*T+3 by positivity) (Real.exp_pos (-T)).le]

private theorem large_gaussian_mass {W H : ℝ} (hW : 0 < W) (hH : 0≤H) :
    (∫ u : ℝ in 0..H, (W+W^2*u^2)*Real.exp (-(2/5)*W*u^2)) ≤ 9*Real.sqrt W := by
  let v := Real.sqrt W
  have hv : 0<v := Real.sqrt_pos.mpr hW
  have hv2 : v^2=W := Real.sq_sqrt hW.le
  let f (t : ℝ) := (1+t^2)*Real.exp (-t)
  have h1 : Continuous (fun u : ℝ => (W+W^2*u^2)*Real.exp (-(2/5)*W*u^2)) := by fun_prop
  have h2 : Continuous (fun u : ℝ => (3*W)*f (v*u)) := by dsimp [f]; fun_prop
  have hcmp := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) hH (h1.intervalIntegrable _ _) (h2.intervalIntegrable _ _)
    (fun u _ => by
      have hscale : W+W^2*u^2 = W*(1+(v*u)^2) := by rw [mul_pow,hv2]; ring
      have htan : -(2/5)*W*u^2 ≤ 1-v*u := by
        rw [← hv2]; nlinarith only [sq_nonneg (v*u-5/4)]
      have hE := Real.exp_le_exp.mpr htan
      rw [sub_eq_add_neg,Real.exp_add] at hE
      have h3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
      rw [hscale]
      dsimp only [f]
      apply (mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le))
        (by positivity : 0≤W*(1+(v*u)^2))).trans_eq
      ring)
  rw [intervalIntegral.integral_const_mul] at hcmp
  have hr := intervalIntegral.smul_integral_comp_mul_left (a:=(0:ℝ)) (b:=H) f v
  simp only [smul_eq_mul,mul_zero] at hr
  have ht := poly_exp_moment (mul_nonneg hv.le hH)
  change (∫ t : ℝ in 0..v*H, f t) ≤ 3 at ht
  rw [← hr] at ht
  apply hcmp.trans
  change _ ≤ 9*v
  nlinarith only [mul_le_mul_of_nonneg_left ht hv.le,congrArg (fun t => t*(∫ x : ℝ in 0..H,f (v*x))) hv2]

/-- Twice integrating a complex Gaussian on a finite interval yields a
uniform lower bound at large complex linear drift. -/
theorem large_gaussian_first_term (M Q : ℂ) {W H : ℝ} (hW : 0<W) (hH : 0≤H)
    (hM : 0≤M.re) (hQ : (4/5)*W ≤ Q.re) (hN : ‖Q‖ ≤ W) :
    let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
    ‖M‖ ≤ ‖M‖^2*‖∫ u : ℝ in 0..H, F u‖ +
      (‖M‖+W*H)*Real.exp (-(2/5)*W*H^2) + 9*Real.sqrt W := by
  let F (u : ℝ) := Complex.exp (-(u:ℂ)*M-((u^2/2:ℝ):ℂ)*Q)
  let V (u : ℝ) := (M-(u:ℂ)*Q)*F u
  have hdF (u : ℝ) : HasDerivAt F ((-M-(u:ℂ)*Q)*F u) u := by
    have h1 := ((hasDerivAt_id u).ofReal_comp).neg.mul_const M
    have h2 := (((hasDerivAt_id u).pow 2).div_const 2).ofReal_comp.mul_const Q
    convert (h1.sub h2).cexp using 1 <;> first | rfl | (dsimp [F]; push_cast; ring)
  have hdV (u : ℝ) : HasDerivAt V ((-M^2 + (Q^2*(u:ℂ)^2-Q))*F u) u := by
    have h := (((hasDerivAt_id u).ofReal_comp).mul_const Q).const_sub M
    convert h.mul (hdF u) using 1 <;> first | rfl | (dsimp [V]; push_cast; ring)
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun x => (hdF x).continuousAt)
  have hcont : Continuous (fun u : ℝ => (-M^2 + (Q^2*(u:ℂ)^2-Q))*F u) := by fun_prop
  have hid := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=H) (fun u _ => hdV u) (hcont.intervalIntegrable _ _)
  let J (u : ℝ) := (Q^2*(u:ℂ)^2-Q)*F u
  have hJ : Continuous J := by dsimp [J]; fun_prop
  have hEq : M = M^2*(∫ u : ℝ in 0..H,F u) + V H - (∫ u : ℝ in 0..H,J u) := by
    have h0 : V 0 = M := by simp [V,F]
    rw [h0] at hid
    simp_rw [add_mul] at hid
    rw [intervalIntegral.integral_add ((hFc.const_mul _).intervalIntegrable _ _) (hJ.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at hid
    change -M^2*_ + (∫ u : ℝ in 0..H,J u) = V H - M at hid
    linear_combination hid
  have hFbound (u : ℝ) (hu : 0≤u) : ‖F u‖ ≤ Real.exp (-(2/5)*W*u^2) := by
    dsimp only [F]; rw [Complex.norm_exp]; apply Real.exp_le_exp.mpr
    rw [← Complex.ofReal_neg]
    simp only [Complex.sub_re, Complex.mul_re,Complex.ofReal_re, Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg hu hM,mul_le_mul_of_nonneg_left hQ (sq_nonneg u)]
  have hEnd : ‖V H‖ ≤ (‖M‖+W*H)*Real.exp (-(2/5)*W*H^2) := by
    rw [show V H = (M-(H:ℂ)*Q)*F H from rfl,norm_mul]
    apply mul_le_mul ((norm_sub_le _ _).trans _) (hFbound _ hH) (norm_nonneg _) (by positivity)
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hH,mul_comm W]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hN hH) _
  have hJint : ‖∫ u : ℝ in 0..H,J u‖ ≤ 9*Real.sqrt W := by
    apply le_trans _ (large_gaussian_mass hW hH)
    have hg : Continuous (fun u : ℝ => (W+W^2*u^2)*Real.exp (-(2/5)*W*u^2)) := by fun_prop
    apply intervalIntegral.norm_integral_le_of_norm_le hH _ (hg.intervalIntegrable _ _)
    apply Filter.Eventually.of_forall; intro u hu
    change ‖(Q^2*(u:ℂ)^2-Q)*F u‖ ≤ _
    rw [norm_mul]
    apply mul_le_mul ((norm_sub_le _ _).trans _) (hFbound u hu.1.le) (norm_nonneg _) (by positivity)
    rw [norm_mul,norm_pow,norm_pow,Complex.norm_real,Real.norm_of_nonneg hu.1.le,add_comm W]
    exact add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg Q) hN 2) (sq_nonneg u)) hN
  change ‖M‖ ≤ ‖M‖^2*_ + _ + _
  calc
    _ = ‖M^2*(∫ u : ℝ in 0..H,F u) + V H - (∫ u : ℝ in 0..H,J u)‖ := congrArg norm hEq
    _ ≤ _ := by
      apply (norm_sub_le _ _).trans
      apply add_le_add ((norm_add_le _ _).trans _) hJint
      rw [norm_mul,norm_pow]; exact add_le_add le_rfl hEnd

end Borcea