import Borcea.EndpointMiddleGaussianAdjoint

namespace Borcea
open BorceaVariance MeasureTheory Set Filter
open scoped Topology

private theorem gaussianOnRay (M Q : ℂ) (hM : 0≤M.re) (hQ : 0<Q.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-markedGaussianPhase M Q t)) (Ioi 0) := by
  apply (integrable_exp_neg_mul_sq (show 0<Q.re/2 by positivity)).integrableOn.mono'
    ((by unfold markedGaussianPhase; fun_prop : Continuous (fun t : ℝ => Complex.exp (-markedGaussianPhase M Q t))).aestronglyMeasurable)
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro t ht
  rw [Complex.norm_exp,Real.exp_le_exp]
  simp only [markedGaussianPhase,Complex.neg_re,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  nlinarith only [mul_nonneg (le_of_lt ht) hM]

private theorem integral_Ioi_translated (f : ℝ → ℂ) (a : ℝ) :
    (∫ t : ℝ in Ioi 0,f (t+a)) = ∫ t : ℝ in Ioi a,f t := by
  classical
  rw [←integral_indicator measurableSet_Ioi,←integral_indicator measurableSet_Ioi]
  have h (t : ℝ) : (Ioi 0).indicator (fun t => f (t+a)) t=(Ioi a).indicator f (t+a) := by
    by_cases ht : 0<t
    · simp [Set.indicator,ht,show a<t+a by linarith]
    · simp [Set.indicator,ht,show ¬a<t+a by linarith]
  simp_rw [h]
  exact integral_add_right_eq_self _ _

/-- Translation along the marked segment adds the quadratic coefficient
times the distance travelled to the linear drift. -/
theorem markedGaussianAdjoint_translate (M Q : ℂ) (hM : 0≤M.re) (hQ : 0<Q.re)
    {t : ℝ} (ht : 0≤t) :
    markedGaussianAdjoint M Q t =
      ∫ u : ℝ in Ioi 0,Complex.exp (-markedGaussianPhase (M+(t:ℂ)*Q) Q u) := by
  let P := markedGaussianPhase M Q
  let F := fun u : ℝ => Complex.exp (-P u)
  have hi := intervalIntegral.integral_Ioi_sub_Ioi (gaussianOnRay M Q hM hQ) ht
  change (∫u : ℝ in Ioi 0,F u) - (∫u : ℝ in Ioi t,F u) = ∫u in (0:ℝ)..t,F u at hi
  change Complex.exp (P t)*((∫u : ℝ in Ioi 0,F u)-(∫u in (0:ℝ)..t,F u))=_
  rw [←hi,sub_sub_cancel,←integral_Ioi_translated,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  dsimp [F,P,markedGaussianPhase]
  rw [←Complex.exp_add]
  congr 1
  push_cast
  ring

/-- The basic Gaussian bound for the adjoint along the whole ray. -/
theorem markedGaussianAdjoint_mass (M Q : ℂ) (hM : 0≤M.re) (hQ : 0<Q.re)
    {t : ℝ} (ht : 0≤t) :
    ‖markedGaussianAdjoint M Q t‖ ≤ Real.sqrt (Real.pi/(Q.re/2))/2 := by
  rw [markedGaussianAdjoint_translate M Q hM hQ ht,←integral_gaussian_Ioi]
  apply norm_integral_le_of_norm_le (integrable_exp_neg_mul_sq (show 0<Q.re/2 by positivity)).integrableOn
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro u hu
  rw [Complex.norm_exp,Real.exp_le_exp]
  simp only [markedGaussianPhase,Complex.neg_re,Complex.add_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  nlinarith only [mul_nonneg hu.le hM,mul_nonneg hu.le (mul_nonneg ht hQ.le)]

/-- Integration by parts preserves a uniform bound after multiplication by
the full complex drift, including when its imaginary part is large. -/
theorem markedGaussianAdjoint_drift (M Q : ℂ) (hM : 0≤M.re) (hQ : 0<Q.re)
    {t : ℝ} (ht : 0≤t) :
    ‖M‖*‖markedGaussianAdjoint M Q t‖≤1+‖Q‖/Q.re := by
  let D := M+(t:ℂ)*Q
  let F := fun u : ℝ => Complex.exp (-markedGaussianPhase D Q u)
  let U := fun u : ℝ => Real.exp (-(Q.re*(t*u+u^2/2)))
  let G := fun u : ℝ => Real.exp (-(Q.re/2)*u^2)
  have hD : 0≤D.re := by
    dsimp only [D]; rw [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    positivity
  have hFI : IntegrableOn F (Ioi 0) := gaussianOnRay D Q hD hQ
  have hG : IntegrableOn G (Ioi 0) := (integrable_exp_neg_mul_sq (show 0<Q.re/2 by positivity)).integrableOn
  have huG : IntegrableOn (fun u : ℝ => u*G u) (Ioi 0) := by
    simpa only [G,Real.rpow_two,Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=2) (s:=1) (by norm_num) (by norm_num) (show 0<Q.re/2 by positivity))
  have hu (u : ℝ) (hu : 0≤u) : U u≤G u := by
    apply Real.exp_le_exp.mpr
    nlinarith only [mul_nonneg hQ.le (mul_nonneg ht hu)]
  have hf (u : ℝ) (hu : 0≤u) : ‖F u‖≤U u := by
    dsimp only [F,U,D,markedGaussianPhase]
    rw [Complex.norm_exp,Real.exp_le_exp]
    simp only [Complex.neg_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_nonneg hu hM]
  let H := fun u : ℝ => (t+u)*U u
  let B := fun u : ℝ => ((t+u:ℝ):ℂ)*F u
  have hH : IntegrableOn H (Ioi 0) := by
    apply ((hG.const_mul t).add huG).mono' ((by dsimp [H,U]; fun_prop : Continuous H).aestronglyMeasurable)
    apply ae_restrict_of_forall_mem measurableSet_Ioi
    intro u hu'
    change ‖(t+u)*U u‖≤t*G u+u*G u
    rw [Real.norm_of_nonneg (mul_nonneg (add_nonneg ht hu'.le) (Real.exp_nonneg _)),←add_mul]
    exact mul_le_mul_of_nonneg_left (hu u hu'.le) (add_nonneg ht hu'.le)
  have hB (u : ℝ) (hu' : 0≤u) : ‖B u‖≤H u := by
    dsimp only [B,H]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (add_nonneg ht hu')]
    exact mul_le_mul_of_nonneg_left (hf u hu') (add_nonneg ht hu')
  have hBI : IntegrableOn B (Ioi 0) := hH.mono'
    ((by dsimp [B,F,markedGaussianPhase]; fun_prop : Continuous B).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu' => hB u hu'.le)
  have hGl : Tendsto G atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
    ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (show -(Q.re/2)<0 by linarith))
  have hUl : Tendsto U atTop (𝓝 0) := squeeze_zero' (Eventually.of_forall fun _ => Real.exp_nonneg _)
    (by filter_upwards [eventually_ge_atTop (0:ℝ)] with u h; exact hu u h) hGl
  have hFl : Tendsto F atTop (𝓝 0) := squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u h
    exact hf u h) hUl
  have dU u : HasDerivAt U (-Q.re*H u) u := by
    have d := (((((hasDerivAt_id u).const_mul t).add (((hasDerivAt_id u).pow 2).div_const 2)).const_mul Q.re).neg).exp
    convert d using 1 <;> first | rfl | (dsimp [U,H]; ring)
  have dF u : HasDerivAt F ((-M)*F u+(-Q)*B u) u := by
    have d := ((((hasDerivAt_id u).ofReal_comp.mul_const D).add
      ((((hasDerivAt_id u).pow 2).div_const 2).ofReal_comp.mul_const Q)).neg).cexp
    convert d using 1 <;> first | rfl | (dsimp [F,B,D,markedGaussianPhase]; push_cast; ring)
  have hU := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u (_ : u∈Ici (0:ℝ)) => dU u)
    (hH.const_mul (-Q.re)) hUl
  rw [integral_const_mul,show U 0=1 by simp [U],zero_sub] at hU
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u (_ : u∈Ici (0:ℝ)) => dF u)
    ((hFI.const_mul (-M)).add (hBI.const_mul (-Q))) hFl
  rw [integral_add (hFI.const_mul _) (hBI.const_mul _),integral_const_mul,integral_const_mul,
    show F 0=1 by simp [F,markedGaussianPhase],zero_sub] at hI
  have hT := norm_integral_le_of_norm_le hH (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu' => hB u hu'.le)
  rw [markedGaussianAdjoint_translate M Q hM hQ ht,←norm_mul]
  change ‖M*∫u : ℝ in Ioi 0,F u‖≤_
  rw [show (M*∫u : ℝ in Ioi 0,F u)=1-Q*(∫u : ℝ in Ioi 0,B u) by linear_combination -hI]
  apply (norm_sub_le _ _).trans
  rw [norm_one,norm_mul]
  apply add_le_add_right
  apply (mul_le_mul_of_nonneg_left hT (norm_nonneg Q)).trans
  rw [le_div_iff₀ hQ]
  nlinarith only [congrArg (fun x : ℝ => ‖Q‖*x) hU]

/-- Uniform normalized weight for the angular sector with quadratic
real part at least 54 percent of the second moment. -/
theorem markedGaussianAdjoint_weight (M Q : ℂ) {W t : ℝ} (hW : 0<W)
    (hM : 0≤M.re) (hQ : 54/100*W≤Q.re) (hN : ‖Q‖≤W) (ht : 0≤t) :
    (Real.sqrt W+‖M‖)*‖markedGaussianAdjoint M Q t‖ ≤ 23/5 := by
  have hC : 0<Q.re := (show 0<54/100*W by positivity).trans_le hQ
  have hm := markedGaussianAdjoint_mass M Q hM hC ht
  have hd := markedGaussianAdjoint_drift M Q hM hC ht
  have hcap : ‖Q‖/Q.re≤50/27 := (div_le_iff₀ hC).mpr (by linarith only [hN,hQ])
  have hs : Real.sqrt W*Real.sqrt (Real.pi/(Q.re/2)) ≤ 69/20 := by
    rw [←Real.sqrt_mul hW.le]
    apply (Real.sqrt_le_left (by norm_num)).mpr
    rw [←mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left Real.pi_lt_d2.le hW.le,hQ,hW.le]
  nlinarith only [hd,hcap,mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg W),hs]

end Borcea
