import Borcea.EndpointBridgeLogPanels

namespace Borcea
open BorceaVariance MeasureTheory Set

private theorem band_0_360 : CompactLog.price (26/100) 360 550 (159/1000) (1/6) 8<9/10 := by decide +kernel
private theorem band_0_550 : CompactLog.price (26/100) 550 850 (159/1000) (1/6) 8<9/10 := by decide +kernel
private theorem band_0_850 : CompactLog.price (26/100) 850 1300 (159/1000) (1/6) 8<9/10 := by decide +kernel
private theorem band_0_1300 : CompactLog.price (26/100) 1300 2200 (159/1000) (1/6) 8<9/10 := by decide +kernel
private theorem band_1_360 : CompactLog.price (30/100) 360 550 (205/1000) (21/100) 8<9/10 := by decide +kernel
private theorem band_1_550 : CompactLog.price (30/100) 550 850 (205/1000) (21/100) 8<9/10 := by decide +kernel
private theorem band_1_850 : CompactLog.price (30/100) 850 1300 (205/1000) (21/100) 8<9/10 := by decide +kernel
private theorem band_1_1300 : CompactLog.price (30/100) 1300 2200 (205/1000) (21/100) 8<9/10 := by decide +kernel
private theorem band_2_360 : CompactLog.price (38/100) 360 550 (330/1000) (7/20) 8<9/10 := by decide +kernel
private theorem band_2_550 : CompactLog.price (38/100) 550 850 (330/1000) (7/20) 8<9/10 := by decide +kernel
private theorem band_2_850 : CompactLog.price (38/100) 850 1300 (330/1000) (7/20) 8<9/10 := by decide +kernel
private theorem band_2_1300 : CompactLog.price (38/100) 1300 2200 (330/1000) (7/20) 8<9/10 := by decide +kernel

private theorem upper_drift_price_10000 : EndpointProfile.integralPrice 350 (1/10) (3/5) ≤ 3/10 := by decide +kernel

/-- Three endpoint interpolation bounds cover the inner part of the compact annulus. -/
theorem EndpointViolation.outer_log_10000 {m : ℕ} (hm : 10000≤m) (hmu : m≤15000)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/5≤a) (hA : a≤38/100) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hμ : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hmark : a≤26/100 ∨ (a≤3/10 ∧ 21/100*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re) ∨ 7/20*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re) : False := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let Y := (m:ℝ)*a^2*s
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hmR : (10000:ℝ)≤m := by exact_mod_cast hm
  have hfar j : 1<‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j∈(rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hq j : ‖q j‖≤1 := by
    change ‖((a:ℂ)-ζ j)⁻¹‖≤1
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (hfar j).le
  have hs1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  change s≤1 at hs1
  have hp := v.radius_pos
  have hs0 : 0≤s := QuadraticTangZhang.secondMoment_nonneg q
  have hY0 : 360≤Y := by
    have hh := (v.compact_outer_mass_floor (by omega) ha (by linarith only [hA]) ζ hζ).2.1
    change 36/1000≤a^2*s at hh
    dsimp only [Y]
    nlinarith only [mul_le_mul hmR hh (by norm_num) hmp.le]
  have hYU : Y≤2200 := by
    have hmMax : (m:ℝ)≤15000 := by exact_mod_cast hmu
    dsimp only [Y]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul hmMax (pow_le_pow_left₀ hp.le hA 2)
      (sq_nonneg _) (by norm_num)) hs0,hs1]
  have hcost : a+1/(((m:ℝ)+1)*a)+1/(m:ℝ)≤a+1/500 := by
    have h := mul_le_mul (show (10000:ℝ)≤(m:ℝ)+1 by linarith) ha (by norm_num) (by positivity)
    have hc : 600≤((m:ℝ)+1)*a := by linarith only [h]
    linarith only [one_div_le_one_div_of_le (by norm_num : 0<(600:ℝ)) hc,one_div_le_one_div_of_le (by norm_num : 0<(10000:ℝ)) hmR]
  have hfloor := v.middle_integral_floor_of_core_from300 (by omega) ζ hζ (v.signed_core_radius hm0 ζ hζ)
  have hpos : 0<‖originProduct q a 1‖ := by
    unfold originProduct QuadraticTangZhang.originProduct
    rw [norm_prod]
    apply Finset.prod_pos
    intro j _
    simp only [Complex.ofReal_one,mul_one]
    have h := norm_sub_norm_le (1:ℂ) ((a:ℂ)*q j)
    rw [norm_one,norm_mul,Complex.norm_of_nonneg hp.le] at h
    linarith only [h,hA,mul_le_of_le_one_right hp.le (hq j)]
  have cell (A T U C p L : ℚ) (hT : 0≤(T:ℝ)) (hl : (T:ℝ)≤Y) (hu : Y≤(U:ℝ))
      (hAu : a≤A) (hA' : (A:ℝ)<1) (hC : 0≤(C:ℝ)) (hc : (A:ℝ)≤C*(3*(1-(A:ℝ))^2))
      (hpC : (C:ℝ)≤p) (hL : 0≤(L:ℝ)) (hB : Real.log ‖originProduct q a 1‖≤-(L:ℝ))
      (hP : (p:ℝ)*a*s≤(mean q).re) (hcheck : CompactLog.price A T U C p L<9/10) : False := by
    have hc' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hA'.le) (sub_le_sub_left hAu 1) 2) (mul_nonneg hC (by norm_num : (0:ℝ)≤3))
    have had : a≤(C:ℝ)*(3*(1-a)^2) := by nlinarith only [hAu,hc,hc']
    have hI := CompactLog.price_integral (f:=fun t : ℝ=>a^2*directMajorant q a t)
      (by unfold directMajorant; fun_prop) hT hl hu hAu hA' hC hpC hL (fun t ht =>
        direct_majorant_log_interpolation hm0 q hq hp.le (hAu.trans_lt hA') ht.1 ht.2 had hC hB hP)
    have heq : (∫t in (0:ℝ)..1,t*(a^2*directMajorant q a t)) = a^2*(∫t in (0:ℝ)..1,t*directMajorant q a t) := by
      rw [←intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _; ring
    rw [heq] at hI
    have hpR := (Rat.cast_lt (K:=ℝ)).mpr hcheck
    simp only [CompactLog.price,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_one,Rat.cast_mul,Rat.cast_sub] at hpR
    change _ ≤ a^2*(∫t in (0:ℝ)..1,t*directMajorant q a t) at hfloor
    linarith only [hI,hfloor,hcost,hAu,hpR]
  by_cases big : (3/5)*a*s≤(mean q).re
  · have hi := weighted_quadratic_integral_price hm0 q hp.le (T:=350) (P:=3/5) (by norm_num) (by norm_num)
      (by norm_num; change _≤Y; linarith only [hY0]) (by norm_num; exact big)
    have hh : ((EndpointProfile.integralPrice 350 ((3/5)-1/2) (3/5):ℚ):ℝ)≤3/10 := by
      rw [show (3/5:ℚ)-1/2=1/10 by norm_num]
      have hx := (Rat.cast_le (K:=ℝ)).mpr upper_drift_price_10000
      simpa only [Rat.cast_div,Rat.cast_ofNat] using hx
    change _≤a^2*(∫t in (0:ℝ)..1,t*directMajorant q a t) at hfloor
    linarith only [hh,hfloor,hi,hcost,hA]
  have hdL : (mean q).re≤3/5*a := by
    nlinarith only [le_of_not_ge big,mul_le_of_le_one_right hp.le hs1]
  let D := ∏j,‖(a:ℂ)-ζ j‖
  let ω := (∑j,|‖z j‖-1|)/((m:ℝ)+1)
  have hD : 1≤D := Finset.one_le_prod fun j _=>(hfar j).le
  have h8 : Real.exp (8:ℝ)≤3100 := by
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1≤272/100 by linarith only [Real.exp_one_lt_d9]) 8
    rw [←Real.exp_nat_mul] at h; norm_num at h; linarith only [h]
  have hr : 100≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hmR])
  have hB : Real.log ‖originProduct q a 1‖≤-8 := by
    rw [Real.log_le_iff_le_exp hpos,Real.exp_neg,←one_div]
    apply le_trans _ (one_div_le_one_div_of_le (Real.exp_pos _) h8)
    by_cases hd : 60≤D
    · have h := v.median_derivative_product_cap (by omega) ζ hζ
      change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D)≤33/20 at h
      nlinarith only [h,mul_le_mul_of_nonneg_left (mul_le_mul hr hd (by norm_num) (Real.sqrt_nonneg _)) hpos.le]
    · have h := v.real_drift_radial_defect hm0 ζ hζ
      change (m:ℝ)*(a-(mean q).re-ω)≤D-D⁻¹ at h
      have hω : 71/1000≤ω := by
        by_contra! bad
        have he : (65/10000:ℝ)<a-(mean q).re-ω := by linarith only [ha,hdL,bad]
        nlinarith only [h,le_of_not_ge hd,inv_nonneg.mpr (by linarith only [hD] : 0≤D),
          mul_le_mul hmR he.le (by norm_num) hmp.le]
      have he := v.median_derivative_radial_cap (by omega) ζ hζ (by norm_num : 0≤(71/1000:ℝ)) hω
      change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D)≤33/10*Real.exp (-((m:ℝ)+1)*(71/1000)^2/8) at he
      have hh := (Real.exp_le_exp.mpr (show -((m:ℝ)+1)*(71/1000)^2/8 ≤ -(6:ℝ) by linarith only [hmR])).trans
        (show Real.exp (-(6:ℝ))≤1/200 by
          rw [Real.exp_neg,←one_div]
          exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) (exp_lower_quadratic_after_nat 6 (by norm_num : (6:ℝ)≤6))))
      nlinarith only [he,hh,mul_le_mul_of_nonneg_left (mul_le_mul hr hD zero_le_one (Real.sqrt_nonneg _)) hpos.le]
  rcases hmark with ha26 | ⟨ha30,h21⟩ | h35
  · by_cases hy550 : Y≤550
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [hY0])
        (by norm_num; exact hy550) (by norm_num; linarith only [ha26])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; change a*s/6≤_ at hμ; linarith only [hμ]) band_0_360
    by_cases hy850 : Y≤850
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [hy550])
        (by norm_num; exact hy850) (by norm_num; linarith only [ha26])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; change a*s/6≤_ at hμ; linarith only [hμ]) band_0_550
    by_cases hy1300 : Y≤1300
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [hy850])
        (by norm_num; exact hy1300) (by norm_num; linarith only [ha26])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; change a*s/6≤_ at hμ; linarith only [hμ]) band_0_850
    exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [hy1300])
        (by norm_num; exact hYU) (by norm_num; linarith only [ha26])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; change a*s/6≤_ at hμ; linarith only [hμ]) band_0_1300
  · by_cases hy550 : Y≤550
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [hY0])
        (by norm_num; exact hy550) (by norm_num; linarith only [ha30])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; change _*a*s≤_ at h21; linarith only [h21]) band_1_360
    by_cases hy850 : Y≤850
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [hy550])
        (by norm_num; exact hy850) (by norm_num; linarith only [ha30])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; change _*a*s≤_ at h21; linarith only [h21]) band_1_550
    by_cases hy1300 : Y≤1300
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [hy850])
        (by norm_num; exact hy1300) (by norm_num; linarith only [ha30])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; change _*a*s≤_ at h21; linarith only [h21]) band_1_850
    exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [hy1300])
        (by norm_num; exact hYU) (by norm_num; linarith only [ha30])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; change _*a*s≤_ at h21; linarith only [h21]) band_1_1300
  · by_cases hy550 : Y≤550
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [hY0])
        (by norm_num; exact hy550) (by norm_num; linarith only [hA])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; change _*a*s≤_ at h35; linarith only [h35]) band_2_360
    by_cases hy850 : Y≤850
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [hy550])
        (by norm_num; exact hy850) (by norm_num; linarith only [hA])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; change _*a*s≤_ at h35; linarith only [h35]) band_2_550
    by_cases hy1300 : Y≤1300
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [hy850])
        (by norm_num; exact hy1300) (by norm_num; linarith only [hA])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; change _*a*s≤_ at h35; linarith only [h35]) band_2_850
    exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [hy1300])
        (by norm_num; exact hYU) (by norm_num; linarith only [hA])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; change _*a*s≤_ at h35; linarith only [h35]) band_2_1300

end Borcea
