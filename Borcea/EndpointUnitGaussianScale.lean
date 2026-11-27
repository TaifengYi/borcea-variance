import Borcea.EndpointUnitGaussianRay

namespace Borcea
open MeasureTheory Filter Set
open scoped Topology

private theorem unit_ray_bound {z : ℂ} (hz : 0≤z.re) :
    ‖unitGaussianRay z‖≤∫u in Ioi (0:ℝ),Real.exp (-(1/2)*u^2) := by
  apply norm_integral_le_of_norm_le (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/2)).integrableOn
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro u hu
  rw [Complex.norm_exp,Real.exp_le_exp,←Complex.ofReal_neg]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  nlinarith only [mul_nonneg hu.le hz]

/-- The complex square-root normalization of the half-Gaussian follows by
integrating its differential equation on the translated ray. -/
theorem unitGaussianRay_scale (L c w : ℂ) (hL : 0≤L.re) (hc : 0<c.re)
    (hw : w^2=c) (hr : 0<w.re) :
    (∫t : ℝ in Ioi 0,Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)) =
      unitGaussianRay (L/w)/w := by
  let F (t : ℝ) := Complex.exp (-(t:ℂ)*L-((t^2/2:ℝ):ℂ)*c)
  let p (t : ℝ) := L/w+w*(t:ℂ)
  let A (t : ℝ) := F t*unitGaussianRay (p t)/w
  let G (t : ℝ) := Real.exp (-(c.re/2)*t^2)
  have hw0 : w≠0 := by intro f;rw [f] at hr;simp at hr
  have hG : IntegrableOn G (Ioi 0) := (integrable_exp_neg_mul_sq (show 0<c.re/2 by positivity)).integrableOn
  have hF (t : ℝ) (ht : 0≤t) : ‖F t‖≤G t := by
    dsimp only [F,G];rw [Complex.norm_exp,Real.exp_le_exp,←Complex.ofReal_neg]
    simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg ht hL]
  have FI : IntegrableOn F (Ioi 0) := hG.mono' (by dsimp [F];fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht=>hF t ht.le)
  have dA (t : ℝ) : HasDerivAt A (-F t) t := by
    have dF : HasDerivAt F ((-L-(t:ℂ)*c)*F t) t := by
      convert ((((hasDerivAt_id t).ofReal_comp).neg.mul_const L).sub
        ((((hasDerivAt_id t).pow 2).div_const 2).ofReal_comp.mul_const c)).cexp using 1 <;>
        first | rfl | (dsimp [F];push_cast;ring)
    have hh := (unitGaussianRay_deriv (p t)).comp (t:ℂ)
      (((hasDerivAt_id (t:ℂ)).const_mul w).const_add (L/w))
    have dK : HasDerivAt (fun t:ℝ=>unitGaussianRay (p t)) ((p t*unitGaussianRay (p t)-1)*w) t := by
      simpa only [p,Function.comp_def,id_eq,mul_one] using! hh.comp_ofReal
    apply ((dF.mul dK).div_const w).congr_deriv
    dsimp only [p];rw [←hw];field_simp;ring
  have gl : Tendsto G atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (show -(c.re/2)<0 by linarith))
  let B := ∫u in Ioi (0:ℝ),Real.exp (-(1/2)*u^2)
  have lim : Tendsto A atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa using gl.mul_const (B/‖w‖))
    filter_upwards [eventually_ge_atTop (max 0 (-(L/w).re/w.re))] with t ht
    have pos : 0≤(p t).re := by
      dsimp only [p];rw [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
      linarith only [(div_le_iff₀ hr).mp ((le_max_right _ _).trans ht)]
    dsimp only [A];rw [norm_div,norm_mul,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul (hF t ((le_max_left _ _).trans ht)) (unit_ray_bound pos)
      (norm_nonneg _) (Real.exp_pos _).le) (norm_nonneg _)
  have f := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t (_ : t∈Ici (0:ℝ))=>dA t) FI.neg lim
  rw [integral_neg,zero_sub,neg_inj] at f
  simpa [A,F,p] using f

end Borcea
