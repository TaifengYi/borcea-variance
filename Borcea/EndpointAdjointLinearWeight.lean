import Borcea.EndpointMiddleAdjointCells

namespace Borcea
open MeasureTheory Set Filter
open scoped Topology

/-- The real linear drift bounds the moment in the adjoint integration by parts,
also for arbitrarily small positive real quadratic coefficient. -/
theorem markedGaussianAdjoint_linear_drift (M Q : ℂ) (hM : 0<M.re) (hQ : 0<Q.re)
    {l t : ℝ} (hl : 0≤l) (ht : l≤t) :
    let d := M.re+l*Q.re
    ‖M‖*‖markedGaussianAdjoint M Q t‖ ≤ 1+‖Q‖*(t/d+1/d^2) := by
  intro d
  let D := M+(t:ℂ)*Q
  let F := fun u : ℝ => Complex.exp (-markedGaussianPhase D Q u)
  let U := fun u : ℝ => Real.exp (-d*u)
  let H := fun u : ℝ => (t+u)*U u
  let B := fun u : ℝ => ((t+u:ℝ):ℂ)*F u
  have dp : 0<d := by dsimp [d]; positivity
  have ht0 := hl.trans ht
  have hD : d≤D.re := by
    dsimp only [D,d];simp only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_right ht hQ.le]
  have hf (u : ℝ) (hu : 0≤u) : ‖F u‖ ≤ U u := by
    dsimp only [F,U,markedGaussianPhase]
    rw [Complex.norm_exp,Real.exp_le_exp]
    simp only [Complex.neg_re,Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hD hu,mul_nonneg (sq_nonneg u) hQ.le]
  have ui : IntegrableOn U (Ioi 0) := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr dp) 0
  have mi : IntegrableOn (fun u:ℝ=>u*U u) (Ioi 0) := by
    simpa only [U,Real.rpow_one] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p:=1) (s:=1) (by norm_num) (by norm_num) dp)
  have hH : IntegrableOn H (Ioi 0) := by
    have eq : H = fun u=>t*U u+u*U u := by funext u;unfold H;ring
    rw [eq];exact (ui.const_mul t).add mi
  have hFI : IntegrableOn F (Ioi 0) :=
    ui.mono' ((by dsimp [F,markedGaussianPhase];fun_prop : Continuous F).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => hf u hu.le)
  have hB (u : ℝ) (hu : 0≤u) : ‖B u‖≤H u := by
    dsimp only [B,H]
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (add_nonneg ht0 hu)]
    exact mul_le_mul_of_nonneg_left (hf u hu) (add_nonneg ht0 hu)
  have hBI : IntegrableOn B (Ioi 0) := hH.mono'
    ((by dsimp [B,F,markedGaussianPhase];fun_prop : Continuous B).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => hB u hu.le)
  have ul : Tendsto U atTop (𝓝 0) := Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr dp))
  have fl : Tendsto F atTop (𝓝 0) := squeeze_zero_norm' (by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu; exact hf u hu) ul
  have dF u : HasDerivAt F ((-M)*F u+(-Q)*B u) u := by
    have h := ((((hasDerivAt_id u).ofReal_comp.mul_const D).add
      ((((hasDerivAt_id u).pow 2).div_const 2).ofReal_comp.mul_const Q)).neg).cexp
    convert h using 1 <;> first | rfl | (dsimp [F,B,D,markedGaussianPhase]; push_cast; ring)
  have ident := integral_Ioi_of_hasDerivAt_of_tendsto' (fun u (_ : u∈Ici (0:ℝ)) => dF u)
    ((hFI.const_mul (-M)).add (hBI.const_mul (-Q))) fl
  rw [integral_add (hFI.const_mul _) (hBI.const_mul _),integral_const_mul,integral_const_mul,
    show F 0=1 by simp [F,markedGaussianPhase],zero_sub] at ident
  have hint := integral_exp_mul_Ioi (neg_lt_zero.mpr dp) 0
  simp only [mul_zero,Real.exp_zero,neg_div_neg_eq] at hint
  have moment : (∫u : ℝ in Ioi 0,u*U u) = 1/d^2 := by
    have h := integral_rpow_mul_exp_neg_mul_rpow (p:=1) (q:=1) (by norm_num) (by norm_num) dp
    norm_num [Real.rpow_neg dp.le,Real.rpow_natCast,Real.Gamma_nat_eq_factorial] at h
    simpa [U,one_div] using h
  have hv : (∫u : ℝ in Ioi 0,H u)=t/d+1/d^2 := by
    dsimp only [H];simp_rw [add_mul];rw [integral_add (ui.const_mul t) mi,integral_const_mul,moment]
    change t*(∫u : ℝ in Ioi 0,Real.exp (-d*u))+_=_
    rw [hint];ring
  have tb := norm_integral_le_of_norm_le hH (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => hB u hu.le)
  rw [markedGaussianAdjoint_translate M Q hM.le hQ ht0,←norm_mul]
  change ‖M*(∫u : ℝ in Ioi 0,F u)‖≤_
  rw [show M*(∫u : ℝ in Ioi 0,F u)=1-Q*(∫u : ℝ in Ioi 0,B u) by linear_combination -ident]
  rw [hv] at tb
  exact (norm_sub_le _ _).trans (by rw [norm_one,norm_mul];linarith only [mul_le_mul_of_nonneg_left tb (norm_nonneg Q)])

end Borcea
