import Borcea.EndpointBridgeMassFloor
import Borcea.EndpointMiddleSignedIntegral
import Borcea.EndpointCompactDeleted

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- On the inner annulus, angular curvature controls the omitted-product
integral even when its quadratic coefficient turns negative near the median. -/
theorem EndpointViolation.inner_moderate_drift_6000 {m : ℕ} (hm : 6000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (hA : a≤1/5) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤23/100*a*secondMoment (reciprocalFamily a ζ)) : False := by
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
  have hs := (v.compact_inner_mass_floor (by omega) ha hA ζ hζ).1
  change 1-a^2≤s at hs
  have hsl : 24/25≤s := by nlinarith only [hs,pow_le_pow_left₀ hp.le hA 2]
  have hw0 : 0<W := by rw [hW]; exact mul_pos hmp ((by norm_num : (0:ℝ)<24/25).trans_le hsl)
  let ρ := R/(a*W)
  have hρ : R=ρ*(a*W) := by dsimp only [ρ];field_simp
  change a*s/6≤(mean q).re at hlo
  change (mean q).re≤23/100*a*s at hhi
  have h1 : 1/6≤ρ := by
    dsimp only [ρ]
    rw [le_div_iff₀ (mul_pos hp hw0),hW,hR]
    nlinarith only [mul_le_mul_of_nonneg_left hlo hmp.le]
  have h2 : ρ≤23/100 := by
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
  let k := 1/2-2*(1+a)*ρ-a/3-1/48
  have hcore := v.signed_core_radius hm0 ζ hζ
  have hfloor := v.middle_integral_floor_of_core_from300 (by omega) ζ hζ hcore
  have hcost : a+1/(((m:ℝ)+1)*a)+1/(m:ℝ)≤a+1/500 := by
    have h := mul_le_mul (show (6000:ℝ)≤(m:ℝ)+1 by linarith) ha (by norm_num) (by positivity)
    have hc : 600≤((m:ℝ)+1)*a := by linarith only [h]
    linarith only [one_div_le_one_div_of_le (by norm_num : 0<(600:ℝ)) hc,one_div_le_one_div_of_le (by norm_num : 0<(6000:ℝ)) hmR]
  rw [compact_rescale_majorant] at hfloor
  change _ ≤ ∫ u in (0:ℝ)..a,u*directMajorant q u 1 at hfloor
  have cell (l A b e I : ℝ) (hl : 0<l) (hl' : l≤a) (hA' : a≤A) (hb : 0<b) (he : 0≤e)
      (herr : 2≤6000*l*(24/25)*e) (hB1 : b+e≤1/6)
      (hB2 : b+e≤1/2-(1+2*A)*(23/100)-A/3-1/48)
      (hI : 1≤6000*l^2*(24/25)*b^2*I) (hI0 : 0≤I) (hc : I+A+1/500<9/10) : False := by
    have hWlo : 6000*(24/25)≤W := hW ▸ mul_le_mul hmR hsl (by norm_num) hmp.le
    have herr' : 2≤e*(a*W) := by
      nlinarith only [herr,mul_le_mul_of_nonneg_left (mul_le_mul hl' hWlo (by norm_num) hp.le) he]
    have hlow : b+e≤ρ+k := by
      have hpol := mul_le_mul (show 1+2*a≤1+2*A by linarith) h2 (by linarith only [h1]) (by linarith only [hA',hp])
      dsimp only [k]
      nlinarith only [hB2,hpol,hA']
    have hpt u (hu : u∈Icc (0:ℝ) a) : directMajorant q u 1 ≤ W*Real.exp (-(a*W*b)*u) := by
      have h := middle_signed_curved_majorant q hq hu.1 (by linarith only [hu.2,hA]) (W:=W) rfl (R:=R) rfl hj'
        (k:=k) (by dsimp only [k]; linarith only [hu.2])
      apply h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) hw0.le)
      have hSlope : (b+e)*(a*W)≤R+k*W*u := by
        by_cases hk : 0≤k
        · nlinarith only [hρ,mul_le_mul_of_nonneg_left (hB1.trans h1) (mul_nonneg hp.le hw0.le),mul_nonneg (mul_nonneg hk hw0.le) hu.1]
        · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonpos_left hu.2 (le_of_not_ge hk)) hw0.le
          nlinarith only [hρ,hh,mul_le_mul_of_nonneg_left hlow (mul_nonneg hp.le hw0.le)]
      nlinarith only [mul_le_mul_of_nonneg_right hSlope hu.1,mul_le_mul_of_nonneg_right herr' hu.1]
    have hInt := intervalIntegral.integral_mono_on (μ:=volume) hp.le
      ((by unfold directMajorant;fun_prop : Continuous (fun u : ℝ => u*directMajorant q u 1)).intervalIntegrable _ _)
      ((by fun_prop : Continuous (fun u : ℝ => W*(u*Real.exp (-(a*W*b)*u)))).intervalIntegrable _ _) (fun u hu => by
        nlinarith only [mul_le_mul_of_nonneg_left (hpt u hu) hu.1])
    rw [intervalIntegral.integral_const_mul] at hInt
    have hlt := integral_linear_exp (h:=0) hp.le (show 0<a*W*b by positivity)
    simp only [zero_div,zero_add,mul_zero,Real.exp_zero,mul_one] at hlt
    have hfrac : W*(1/(a*W*b)^2)≤I := by
      rw [mul_one_div,div_le_iff₀ (by positivity)]
      have haI := mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_left₀ hl.le hl' 2) hWlo (by norm_num) (sq_nonneg _)) (mul_nonneg (sq_nonneg b) hI0)
      have hh : 1≤a^2*W*b^2*I := by nlinarith only [hI,haI]
      nlinarith only [mul_le_mul_of_nonneg_left hh hw0.le]
    linarith only [hfloor,hcost,hInt.trans ((mul_le_mul_of_nonneg_left hlt hw0.le).trans hfrac),hA',hc]
  by_cases h : a≤23/200
  · exact cell (1/10) (23/200) (77/500) (7/2000) (74/100) (by norm_num) ha h
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h' : a≤7/50
  · exact cell (23/200) (7/50) (27/200) (31/10000) (73/100) (by norm_num) (le_of_not_ge h) h'
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h'' : a≤4/25
  · exact cell (7/50) (4/25) (119/1000) (1/400) (64/100) (by norm_num) (le_of_not_ge h') h''
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h3 : a≤9/50
  · exact cell (4/25) (9/50) (103/1000) (11/5000) (65/100) (by norm_num) (le_of_not_ge h'') h3
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact cell (9/50) (1/5) (883/10000) (1/500) (69/100) (by norm_num) (le_of_not_ge h3) hA
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Borcea
