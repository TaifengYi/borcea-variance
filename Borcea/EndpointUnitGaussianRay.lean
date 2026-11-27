import Borcea.EndpointWideGaussianLarge
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace Borcea
open MeasureTheory Set Filter
open scoped Topology

noncomputable def unitGaussianRay (z : ℂ) : ℂ :=
  ∫u : ℝ in Ioi 0,Complex.exp (-(u:ℂ)*z-((u^2/2:ℝ):ℂ))

private theorem unit_ray_dom (z : ℂ) {x : ℂ} (hx : x∈Metric.ball z 1) {u : ℝ} (hu : 0≤u) :
    ‖Complex.exp (-(u:ℂ)*x-((u^2/2:ℝ):ℂ))‖≤
      Real.exp ((‖z‖+1)^2)*Real.exp (-(1/4)*u^2) := by
  have normx : ‖x‖≤‖z‖+1 := by
    have l : ‖x‖≤‖x-z‖+‖z‖ := by simpa using norm_add_le (x-z) z
    have d : ‖x-z‖<1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hx
    linarith only [l,d]
  have xr : -x.re≤‖z‖+1 := (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans normx)
  rw [Complex.norm_exp,←Real.exp_add,Real.exp_le_exp,←Complex.ofReal_neg]
  simp only [Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  nlinarith only [mul_le_mul_of_nonneg_left xr hu,sq_nonneg (‖z‖+1-u/2)]

theorem unitGaussianRay_deriv (z : ℂ) : HasDerivAt unitGaussianRay (z*unitGaussianRay z-1) z := by
  let F (x : ℂ) (u : ℝ) := Complex.exp (-(u:ℂ)*x-((u^2/2:ℝ):ℂ))
  let d (x : ℂ) (u : ℝ) := (-(u:ℂ))*F x u
  let E := Real.exp ((‖z‖+1)^2)
  let G (u : ℝ) := Real.exp (-(1/4)*u^2)
  have ig : IntegrableOn G (Ioi 0) := (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)).integrableOn
  have ib : IntegrableOn (fun u:ℝ => u*G u) (Ioi 0) := (integrable_mul_exp_neg_mul_sq (by norm_num : (0:ℝ)<1/4)).integrableOn
  have hFi : IntegrableOn (F z) (Ioi 0) := (ig.const_mul E).mono'
    (by dsimp [F];fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu=>unit_ray_dom z
      (Metric.mem_ball_self (by norm_num)) hu.le)
  have der : ∀ x u,HasDerivAt (fun y : ℂ=>F y u) (d x u) x := by
    intro x u
    have h := ((((hasDerivAt_id x).const_mul (-(u:ℂ))).sub_const ((u^2/2:ℝ):ℂ)).cexp)
    convert h using 1 <;> first | rfl | (dsimp [F,d];ring)
  have data := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=volume.restrict (Ioi 0))
    (F:=F) (F':=d) (s:=Metric.ball z 1) (bound:=fun u=>E*(u*G u))
    (Metric.ball_mem_nhds z (by norm_num)) (Eventually.of_forall (fun x=>by dsimp [F];fun_prop))
    hFi (by dsimp [d,F];fun_prop) (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu x hx=>by
      dsimp only [d];rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_of_nonneg hu.le]
      exact (mul_le_mul_of_nonneg_left (unit_ray_dom z hx hu.le) hu.le).trans_eq (by dsimp only [E,G];ring)))
    (ib.const_mul E) (Eventually.of_forall fun u x _=>der x u)
  have limit : Tendsto (F z) atTop (𝓝 0) := by
    have g : Tendsto G atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num : -(1/4:ℝ)<0))
    apply squeeze_zero_norm' _ (by simpa using g.const_mul E)
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
    exact unit_ray_dom z (Metric.mem_ball_self (by norm_num)) hu
  have dF u : HasDerivAt (F z) ((-z)*F z u+d z u) u := by
    have p := (((hasDerivAt_id u).ofReal_comp.neg.mul_const z).sub
      ((((hasDerivAt_id u).pow 2).div_const 2).ofReal_comp)).cexp
    convert p using 1 <;> first | rfl | (dsimp [F,d];push_cast;ring)
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u (_ : u∈Ici (0:ℝ))=>dF u)
    ((hFi.const_mul (-z)).add data.1) limit
  rw [integral_add (hFi.const_mul _) data.1,integral_const_mul,show F z 0=1 by simp [F],zero_sub] at hI
  exact data.2.congr_deriv (by dsimp only [unitGaussianRay,F] at *; linear_combination hI)

end Borcea
