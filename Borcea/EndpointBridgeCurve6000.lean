import Borcea.EndpointBridgeSignedCurvature
import Borcea.EndpointBridgeHalfDecay

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- The signed curvature estimate to 0.65a and the half-disk Gaussian bound
beyond this point exclude moderate drift on the intermediate annulus. -/
theorem EndpointViolation.outer_moderate_curved_6000 {m : ℕ} (hm : 6000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 26/100≤a) (hA : a≤36/100) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤21/100*a*secondMoment (reciprocalFamily a ζ)) : False := by
  let q := reciprocalFamily a ζ
  let W := ∑ j,‖q j‖^2
  let R := ∑ j,(q j).re
  let J := ∑ j,(q j).im^2
  let s := secondMoment q
  have hp := v.radius_pos
  have hmR : (6000:ℝ)≤m := by exact_mod_cast hm
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by linarith only [hmR]
  have hW : W=(m:ℝ)*s := sum_sq_eq_card_mul_secondMoment hm0 q
  have hR : R=(m:ℝ)*(mean q).re := by
    dsimp only [R]
    rw [←Complex.re_sum,sum_eq_card_mul_mean hm0 q]
    simp only [Complex.mul_re,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]
  have hsf : 1/(1+a)^2≤s := by
    have h := v.floor;rw [←hζ,v.mark_eq] at h
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using h
  have hs0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hF := (div_le_iff₀ (by positivity)).mp hsf
  have hsl : 54/100≤s := by
    have h := pow_le_pow_left₀ (by positivity : 0≤1+a) (show 1+a≤1+36/100 by linarith only [hA]) 2
    nlinarith only [hF,mul_le_mul_of_nonneg_right h hs0]
  have hw0 : 0<W := by rw [hW];exact mul_pos hmp (lt_of_lt_of_le (by norm_num) hsl)
  have hY : 255≤a^2*W := by
    have hh : (26/100)*(1+a)≤a*(1+26/100) := by linarith only [ha]
    have hq := pow_le_pow_left₀ (by positivity : 0≤(26/100:ℝ)*(1+a)) hh 2
    have hy : 425/10000≤a^2*s := by
      nlinarith only [mul_le_mul_of_nonneg_right hq hs0,hF]
    nlinarith only [hW,mul_le_mul hmR hy (by norm_num) hmp.le,congrArg (fun x : ℝ => a^2*x) hW]
  let ρ := R/(a*W)
  have hρ : R=ρ*(a*W) := by dsimp only [ρ];field_simp
  change a*s/6≤(mean q).re at hlo
  change (mean q).re≤21/100*a*s at hhi
  have h1 : 1/6≤ρ := by
    dsimp only [ρ]
    rw [le_div_iff₀ (mul_pos hp hw0),hW,hR]
    nlinarith only [mul_le_mul_of_nonneg_left hlo hmp.le]
  have h2 : ρ≤21/100 := by
    dsimp only [ρ]
    rw [div_le_iff₀ (mul_pos hp hw0),hW,hR]
    nlinarith only [mul_le_mul_of_nonneg_left hhi hmp.le]
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ];simp
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1; rw [norm_inv]
    exact inv_le_one_of_one_le₀ (by simpa only [v.mark_eq,dist_eq_norm] using (v.outside _ (Polynomial.isRoot_of_mem_roots hj)).le)
  obtain ⟨_,_,_,hj,_,_,_⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
  change a*J≤2*(1+a)*(∑ j,q j).re at hj
  rw [Complex.re_sum] at hj
  have hj' : J≤(2*(1+a)*ρ)*W := by
    apply (mul_le_mul_iff_right₀ hp).mp
    nlinarith only [hj,congrArg (fun x : ℝ => 2*(1+a)*x) hρ]
  let b := (65/100)*a
  let k := 1/2-2*(1+a)*ρ-b/3-1/48
  have hb : 0<b := by dsimp [b]; positivity
  have hb1 : b≤a := by dsimp [b];linarith only [hp]
  have hb' : b≤1/4 := by dsimp [b];linarith only [hA]
  have hWlo : 3240≤W := by rw [hW];nlinarith only [mul_le_mul hmR hsl (by norm_num) hmp.le]
  have herr : 2≤(3/1000)*(a*W) := by nlinarith only [mul_le_mul ha hWlo (by norm_num) hp.le]
  have hlow : 99/1000≤ρ+(65/100)*k := by
    dsimp only [k,b]
    nlinarith only [mul_le_mul hA h2 (by linarith only [h1]) (by norm_num),h2,hA]
  have hpt u (hu : u∈Icc (0:ℝ) b) : directMajorant q u 1≤W*Real.exp (-(a*W*(96/1000))*u) := by
    have h := middle_signed_curved_majorant q hq hu.1 (hu.2.trans hb') (W:=W) rfl (R:=R) rfl hj'
      (k:=k) (by dsimp only [k]; linarith only [hu.2])
    apply h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hw0.le)
    have hSlope : (99/1000)*(a*W)≤R+k*W*u := by
      by_cases hk : 0≤k
      · nlinarith only [hρ,mul_le_mul_of_nonneg_left h1 (mul_nonneg hp.le hw0.le),mul_nonneg (mul_nonneg hk hw0.le) hu.1,mul_nonneg hp.le hw0.le]
      · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hu.2 (le_of_not_ge hk)) hw0.le
        dsimp only [b] at hh
        nlinarith only [hρ,hh,mul_le_mul_of_nonneg_left hlow (mul_nonneg hp.le hw0.le)]
    nlinarith only [mul_le_mul_of_nonneg_right hSlope hu.1,mul_le_mul_of_nonneg_right herr hu.1]
  have hc : Continuous (fun u : ℝ => u*directMajorant q u 1) := by unfold directMajorant;fun_prop
  have hInt := intervalIntegral.integral_mono_on (μ:=volume) hb.le (hc.intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun u : ℝ => W*(u*Real.exp (-(a*W*(96/1000))*u)))).intervalIntegrable _ _) (fun u hu => by
      nlinarith only [mul_le_mul_of_nonneg_left (hpt u hu) hu.1])
  rw [intervalIntegral.integral_const_mul] at hInt
  have hlt := integral_linear_exp (h:=0) hb.le (show 0<a*W*(96/1000) by positivity)
  simp only [zero_div,zero_add,mul_zero,Real.exp_zero,mul_one] at hlt
  have hfirst : W*(1/(a*W*(96/1000))^2)≤43/100 := by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hY hw0.le,hw0.le]
  have hRcap : R≤(21/100)*a*W := by
    nlinarith only [hρ,mul_le_mul_of_nonneg_left h2 (mul_nonneg hp.le hw0.le)]
  have htail := intervalIntegral.integral_mono_on (μ:=volume) hb1 (hc.intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun u : ℝ => u*(W*3*Real.exp (-u^2*W/15)))).intervalIntegrable _ _) (fun u hu => by
      have hu0 := hb.le.trans hu.1
      have hh := compact_half_deleted_decay q hq hu0 (by linarith only [hu.2,hA]) (v.segment_factor_budget hm0 ζ hζ hu0 hu.2)
      change directMajorant q u 1≤W*3*Real.exp (-(u^2*W-2*u*R)/5) at hh
      have hl : 65/100*a≤u := hu.1
      exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hRcap hu0,mul_le_mul_of_nonneg_right hl (mul_nonneg hu0 hw0.le),
          mul_nonneg (mul_nonneg hp.le hu0) hw0.le])) (by positivity))) hu0)
  let F (t : ℝ) := -(45/2)*Real.exp (-t^2*W/15)
  have dF (t : ℝ) : HasDerivAt F (t*(W*3*Real.exp (-t^2*W/15))) t := by
    have h := (((((hasDerivAt_id t).pow 2).neg.mul_const W).div_const 15).exp).const_mul (-(45/2))
    convert h using 1 <;> first | rfl | (dsimp [F];ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>dF t)
    ((by fun_prop : Continuous (fun t : ℝ => t*(W*3*Real.exp (-t^2*W/15)))).intervalIntegrable _ _)] at htail
  have hE := (Real.exp_le_exp.mpr (show -b^2*W/15≤ -(6:ℝ) by dsimp only [b];nlinarith only [hY])).trans compact_exp_neg_six
  dsimp only [F] at htail
  have hcore := v.signed_core_radius hm0 ζ hζ
  have hfloor := v.middle_integral_floor_of_core_from300 (by omega) ζ hζ hcore
  have hcst : a+1/(((m:ℝ)+1)*a)+1/(m:ℝ)≤a+1/500 := by
    have hh := mul_le_mul (show (6000:ℝ)≤(m:ℝ)+1 by linarith) ha (by norm_num) (by positivity)
    have hh' : 600≤((m:ℝ)+1)*a := by linarith only [hh]
    linarith only [one_div_le_one_div_of_le (by norm_num : 0<(600:ℝ)) hh',one_div_le_one_div_of_le (by norm_num : 0<(6000:ℝ)) hmR]
  rw [compact_rescale_majorant] at hfloor
  change _≤∫u in (0:ℝ)..a,u*directMajorant q u 1 at hfloor
  rw [←intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 b) (hc.intervalIntegrable b a)] at hfloor
  linarith only [hfloor,hcst,hInt.trans ((mul_le_mul_of_nonneg_left hlt hw0.le).trans hfirst),htail,hE,Real.exp_pos (-a^2*W/15),hA]

end Borcea
