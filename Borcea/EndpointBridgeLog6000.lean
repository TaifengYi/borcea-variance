import Borcea.EndpointBridgeLog10000

namespace Borcea
open BorceaVariance MeasureTheory Set

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem upper_drift_price : EndpointProfile.integralPrice 216 (1/10) (3/5) ≤ 3/10 := by decide +kernel

private theorem price_0_1 : CompactLog.price (24/100) 216 235 (139/1000) (1/6) 7<9/10 := by decide +kernel
private theorem price_0_2 : CompactLog.price (24/100) 235 282 (139/1000) (1/6) 7<9/10 := by decide +kernel
private theorem price_0_3 : CompactLog.price (24/100) 282 413 (139/1000) (1/6) 7<9/10 := by decide +kernel
private theorem price_0_4 : CompactLog.price (24/100) 413 857 (139/1000) (1/6) 7<9/10 := by decide +kernel
private theorem price_0_5 : CompactLog.price (24/100) 857 1450 (139/1000) (1/6) 7<9/10 := by decide +kernel
private theorem price_1_1 : CompactLog.price (26/100) 224 239 (159/1000) (1/6) 8<9/10 := by decide +kernel
private theorem price_1_2 : CompactLog.price (26/100) 239 275 (159/1000) (1/6) 8<9/10 := by decide +kernel
private theorem price_1_3 : CompactLog.price (26/100) 275 371 (159/1000) (1/6) 8<9/10 := by decide +kernel
private theorem price_1_4 : CompactLog.price (26/100) 371 674 (159/1000) (1/6) 8<9/10 := by decide +kernel
private theorem price_1_5 : CompactLog.price (26/100) 674 1450 (159/1000) (1/6) 8<9/10 := by decide +kernel
private theorem price_2_1 : CompactLog.price (30/100) 216 310 (205/1000) (21/100) 8<9/10 := by decide +kernel
private theorem price_2_2 : CompactLog.price (30/100) 310 627 (205/1000) (21/100) 8<9/10 := by decide +kernel
private theorem price_2_3 : CompactLog.price (30/100) 627 1450 (205/1000) (21/100) 8<9/10 := by decide +kernel
private theorem price_3_1 : CompactLog.price (38/100) 216 673 (330/1000) (7/20) 8<9/10 := by decide +kernel
private theorem price_3_2 : CompactLog.price (38/100) 673 1450 (330/1000) (7/20) 8<9/10 := by decide +kernel

/-- Three endpoint interpolation bounds cover the inner part of the compact annulus. -/
theorem EndpointViolation.outer_log_6000 {m : ℕ} (hm : 6000≤m) (hmu : m≤10000)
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
  have hmR : (6000:ℝ)≤m := by exact_mod_cast hm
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
  have hY0 : 216≤Y := by
    have hh := (v.compact_outer_mass_floor (by omega) ha (by linarith only [hA]) ζ hζ).2.1
    change 36/1000≤a^2*s at hh
    dsimp only [Y]
    nlinarith only [mul_le_mul hmR hh (by norm_num) hmp.le]
  have hYU : Y≤1450 := by
    have hmMax : (m:ℝ)≤10000 := by exact_mod_cast hmu
    dsimp only [Y]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul hmMax (pow_le_pow_left₀ hp.le hA 2)
      (sq_nonneg _) (by norm_num)) hs0,hs1]
  have hcost : a+1/(((m:ℝ)+1)*a)+1/(m:ℝ)≤a+1/500 := by
    have h := mul_le_mul (show (6000:ℝ)≤(m:ℝ)+1 by linarith) ha (by norm_num) (by positivity)
    have hc : 600≤((m:ℝ)+1)*a := by linarith only [h]
    linarith only [one_div_le_one_div_of_le (by norm_num : 0<(600:ℝ)) hc,one_div_le_one_div_of_le (by norm_num : 0<(6000:ℝ)) hmR]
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
  · have hi := weighted_quadratic_integral_price hm0 q hp.le (T:=216) (P:=3/5) (by norm_num) (by norm_num)
      (by norm_num; change _≤Y; linarith only [hY0]) (by norm_num; exact big)
    have hh : ((EndpointProfile.integralPrice 216 ((3/5)-1/2) (3/5):ℚ):ℝ)≤3/10 := by
      rw [show (3/5:ℚ)-1/2=1/10 by norm_num]
      have hx := (Rat.cast_le (K:=ℝ)).mpr upper_drift_price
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
  have hr : 77≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hmR])
  have cap (L E D₀ w H V : ℝ) (hE : Real.exp L≤E) (hV : V≤Real.exp H)
      (hV0 : 0<V) (hw : 0≤w) (hD₀ : 0≤D₀)
      (hlarge : 33/20*E≤77*D₀) (hsmall : 33/10*E≤77*V)
      (hwgap : D₀≤6000*(a-(mean q).re-w)) (hH : H≤6000*w^2/8) :
      Real.log ‖originProduct q a 1‖≤-L := by
    rw [Real.log_le_iff_le_exp hpos,Real.exp_neg,←one_div]
    apply le_trans _ (one_div_le_one_div_of_le (Real.exp_pos _) hE)
    rw [le_div_iff₀ ((Real.exp_pos _).trans_le hE)]
    by_cases hd : D₀≤D
    · have h := v.median_derivative_product_cap (by omega) ζ hζ
      change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D)≤33/20 at h
      have hcoef : 33/20*E ≤ Real.sqrt ((m:ℝ)+1)*D := hlarge.trans (mul_le_mul hr hd hD₀ (Real.sqrt_nonneg _))
      nlinarith only [h,mul_le_mul_of_nonneg_left hcoef hpos.le]
    · have h := v.real_drift_radial_defect hm0 ζ hζ
      change (m:ℝ)*(a-(mean q).re-ω)≤D-D⁻¹ at h
      have hw' : w≤ω := by
        by_contra! bad
        have gap : 0≤a-(mean q).re-w := by linarith only [hwgap,hD₀]
        nlinarith only [h,le_of_not_ge hd,hwgap,
          mul_le_mul_of_nonneg_right hmR gap,mul_lt_mul_of_pos_left bad hmp,
          inv_nonneg.mpr (zero_le_one.trans hD)]
      have he := v.median_derivative_radial_cap (by omega) ζ hζ hw hw'
      change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D)≤33/10*Real.exp (-((m:ℝ)+1)*w^2/8) at he
      have hh := (Real.exp_le_exp.mpr (show -((m:ℝ)+1)*w^2/8 ≤ -H by
        nlinarith only [hH,mul_le_mul_of_nonneg_right hmR (sq_nonneg w),sq_nonneg w])).trans
        (show Real.exp (-H)≤1/V by rw [Real.exp_neg,←one_div]; exact one_div_le_one_div_of_le hV0 hV)
      have h₁ := mul_le_mul_of_nonneg_left (mul_le_mul hr hD zero_le_one (Real.sqrt_nonneg _)) hpos.le
      have h₂ : ‖originProduct q a 1‖*77 ≤ (33/10)/V := by
        have hh' := he.trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤33/10))
        calc
          _ ≤ ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D) := by simpa only [mul_one] using h₁
          _ ≤ _ := hh'.trans_eq (by ring)
      have h₃ := (le_div_iff₀ hV0).mp h₂
      nlinarith only [mul_le_mul_of_nonneg_left hsmall hpos.le,h₃]
  have hlog7 : Real.log ‖originProduct q a 1‖≤-7 := by
    have h7 : Real.exp (7:ℝ)≤1120 := by
      have hh := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1≤272/100 by linarith only [Real.exp_one_lt_d9]) 7
      rw [←Real.exp_nat_mul] at hh; norm_num at hh; linarith only [hh]
    apply cap 7 1120 25 (75/1000) (21/5) 60 h7
      (le_trans (by norm_num) (exp_lower_quadratic_after_nat 4 (by norm_num : (4:ℝ)≤21/5)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [ha,hdL]) (by norm_num)
  have hlog8 (ha24 : 24/100≤a) : Real.log ‖originProduct q a 1‖≤-8 := by
    apply cap 8 3100 70 (84/1000) 5 140 h8
      (le_trans (by norm_num) (exp_lower_quadratic_after_nat 5 (by norm_num : (5:ℝ)≤5)))
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by linarith only [ha24,hdL]) (by norm_num)
  by_cases ha24 : a≤24/100
  · by_cases hy235 : Y≤235
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact hY0) (by norm_num; exact hy235)
        (by norm_num; linarith only [ha24]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hlog7) (by norm_num; change a*s/6≤_ at hμ; linarith only [hμ]) price_0_1
    by_cases hy282 : Y≤282
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact le_of_not_ge hy235) (by norm_num; exact hy282)
        (by norm_num; linarith only [ha24]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hlog7) (by norm_num; change a*s/6≤_ at hμ; linarith only [hμ]) price_0_2
    by_cases hy413 : Y≤413
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact le_of_not_ge hy282) (by norm_num; exact hy413)
        (by norm_num; linarith only [ha24]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hlog7) (by norm_num; change a*s/6≤_ at hμ; linarith only [hμ]) price_0_3
    by_cases hy857 : Y≤857
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact le_of_not_ge hy413) (by norm_num; exact hy857)
        (by norm_num; linarith only [ha24]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hlog7) (by norm_num; change a*s/6≤_ at hμ; linarith only [hμ]) price_0_4
    exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact le_of_not_ge hy857) (by norm_num; exact hYU)
        (by norm_num; linarith only [ha24]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hlog7) (by norm_num; change a*s/6≤_ at hμ; linarith only [hμ]) price_0_5
  have hB := hlog8 (le_of_not_ge ha24)
  have h224 : 224≤Y := by
    have hf := v.floor; rw [←hζ,v.mark_eq] at hf
    have hs : 1/(1+a)^2≤s := by
      simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
        Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using hf
    have hF := (div_le_iff₀ (by positivity)).mp hs
    have hsq := pow_le_pow_left₀ (by positivity : 0≤(24/100:ℝ)*(1+a))
      (show 24/100*(1+a)≤a*(1+24/100) by linarith only [le_of_not_ge ha24]) 2
    have hsl : 224/6000≤a^2*s := by
      nlinarith only [mul_le_mul_of_nonneg_right hsq hs0,hF]
    dsimp only [Y]; nlinarith only [mul_le_mul hmR hsl (by norm_num) hmp.le]
  rcases hmark with ha26 | ⟨ha30,h21⟩ | h35
  · by_cases hy239 : Y≤239
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact h224) (by norm_num; exact hy239)
        (by norm_num; linarith only [ha26]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hB) (by norm_num; change a*s/6≤_ at hμ; linarith only [hμ]) price_1_1
    by_cases hy275 : Y≤275
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact le_of_not_ge hy239) (by norm_num; exact hy275)
        (by norm_num; linarith only [ha26]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hB) (by norm_num; change a*s/6≤_ at hμ; linarith only [hμ]) price_1_2
    by_cases hy371 : Y≤371
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact le_of_not_ge hy275) (by norm_num; exact hy371)
        (by norm_num; linarith only [ha26]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hB) (by norm_num; change a*s/6≤_ at hμ; linarith only [hμ]) price_1_3
    by_cases hy674 : Y≤674
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact le_of_not_ge hy371) (by norm_num; exact hy674)
        (by norm_num; linarith only [ha26]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hB) (by norm_num; change a*s/6≤_ at hμ; linarith only [hμ]) price_1_4
    exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact le_of_not_ge hy674) (by norm_num; exact hYU)
        (by norm_num; linarith only [ha26]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hB) (by norm_num; change a*s/6≤_ at hμ; linarith only [hμ]) price_1_5
  · by_cases hy310 : Y≤310
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact hY0) (by norm_num; exact hy310)
        (by norm_num; exact ha30) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hB) (by norm_num; exact h21) price_2_1
    by_cases hy627 : Y≤627
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact le_of_not_ge hy310) (by norm_num; exact hy627)
        (by norm_num; exact ha30) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hB) (by norm_num; exact h21) price_2_2
    exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact le_of_not_ge hy627) (by norm_num; exact hYU)
        (by norm_num; exact ha30) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hB) (by norm_num; exact h21) price_2_3
  · by_cases hy673 : Y≤673
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact hY0) (by norm_num; exact hy673)
        (by norm_num; linarith only [hA]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hB) (by norm_num; exact h35) price_3_1
    exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; exact le_of_not_ge hy673) (by norm_num; exact hYU)
        (by norm_num; linarith only [hA]) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num; exact hB) (by norm_num; exact h35) price_3_2

end Borcea
