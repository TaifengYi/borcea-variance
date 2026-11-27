import Borcea.EndpointBridgeLogCells
import Borcea.EndpointBridgeLogExclusion
import Borcea.EndpointBridgeSignedCurvature
import Borcea.EndpointBridgeRadialCauchy
import Borcea.EndpointSmallMassSound

namespace Borcea.CompactLog
open BorceaVariance MeasureTheory Set SmallMassGrid

private theorem panel_phase {T Y C p L x y t : ℝ}
    (hT : 0≤T) (hY : T≤Y) (hC : 0≤C) (hp : C≤p) (hL : 0≤L)
    (hx : 0≤x) (hxt : x≤t) (hty : t≤y) (hy : y≤1) :
    L*x^2+T*(min (x*(1-x)) (y*(1-y))*(p-C*y)) ≤ L*t^2+Y*t*(1-t)*(p-C*t) := by
  have ht0 := hx.trans hxt
  have ht1 := hty.trans hy
  have hy0 := ht0.trans hty
  have hx1 := hxt.trans ht1
  have h₁ : min (x*(1-x)) (y*(1-y))≤t*(1-t) := by
    by_cases hh : x+t≤1
    · apply (min_le_left _ _).trans
      nlinarith only [mul_nonneg (sub_nonneg.mpr hxt) (sub_nonneg.mpr hh)]
    · apply (min_le_right _ _).trans
      nlinarith only [mul_nonneg (sub_nonneg.mpr hty) (show 0≤y+t-1 by linarith only [hh,hxt,hty])]
  have h₂ : p-C*y≤p-C*t := sub_le_sub_left (mul_le_mul_of_nonneg_left hty hC) p
  have h0 : 0≤p-C*y := by linarith only [hp,mul_le_of_le_one_right hC hy]
  have hq0 : 0≤min (x*(1-x)) (y*(1-y)) := le_min (mul_nonneg hx (sub_nonneg.mpr hx1)) (mul_nonneg hy0 (sub_nonneg.mpr hy))
  have h := mul_le_mul hY (mul_le_mul h₁ h₂ h0 (mul_nonneg ht0 (sub_nonneg.mpr ht1)))
    (mul_nonneg hq0 h0) (hT.trans hY)
  nlinarith only [h,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxt 2) hL]

theorem price_integral {f : ℝ→ℝ} (hf : Continuous f) {A T U C p L : ℚ} {a Y : ℝ}
    (hT : 0≤(T:ℝ)) (hTl : (T:ℝ)≤Y) (hU : Y≤(U:ℝ)) (hA : a≤A) (hA1 : (A:ℝ)<1)
    (hC : 0≤(C:ℝ)) (hp : (C:ℝ)≤p) (hL : 0≤(L:ℝ))
    (h : ∀ t∈Icc (0:ℝ) 1, f t≤Y/(1-a)*Real.exp (-(L:ℝ)*t^2-Y*t*(1-t)*((p:ℝ)-(C:ℝ)*t))) :
    (∫ t in (0:ℝ)..1,t*f t) ≤ (U:ℝ)/(1-(A:ℝ))*((∑j ∈ Finset.range 128,step T C p L j:ℚ):ℝ) := by
  let P (j : ℕ) := (node j:ℝ)
  have hn j : P j=(j:ℝ)/128 := by simp [P,node]
  have hpn j : P j≤P (j+1) := by simp only [hn,Nat.cast_add,Nat.cast_one]; linarith
  have cF : Continuous (fun t : ℝ=>t*f t) := continuous_id.mul hf
  have S := intervalIntegral.sum_integral_adjacent_intervals (a:=P) (n:=128)
    (fun j _=>cF.intervalIntegrable (P j) (P (j+1)) (μ:=volume))
  rw [show P 0=0 by norm_num [hn],show P 128=1 by norm_num [hn]] at S
  rw [←S,Rat.cast_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  let x := node j
  let y := node (j+1)
  let E := (negExp (phase T C p L x y):ℝ)
  let K := (U:ℝ)/(1-(A:ℝ))*E
  have hx : 0≤(x:ℝ) := by simp [x,node]; positivity
  have hy : (y:ℝ)≤1 := by
    dsimp only [y,node]; push_cast
    exact (div_le_one (by norm_num)).mpr (by exact_mod_cast (Finset.mem_range.mp hj))
  have hxy : (x:ℝ)≤y := hpn j
  have ha1 := hA.trans_lt hA1
  have hY0 := hT.trans hTl
  have hB := div_le_div₀ (hY0.trans hU) hU (sub_pos.mpr hA1) (sub_le_sub_left hA 1)
  have hloc (t : ℝ) (ht : t∈Icc (P j) (P (j+1))) : f t≤K := by
    have ht0 := hx.trans ht.1
    have ht1 := ht.2.trans hy
    have hph : (phase T C p L x y:ℝ) ≤ (L:ℝ)*t^2+Y*t*(1-t)*((p:ℝ)-(C:ℝ)*t) := by
      simp only [phase,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_min,Rat.cast_sub,Rat.cast_one]
      exact panel_phase hT hTl hC hp hL hx ht.1 ht.2 hy
    have hph0 : 0≤(phase T C p L x y:ℝ) := by
      simp only [phase,Rat.cast_add,Rat.cast_mul,Rat.cast_pow,Rat.cast_min,Rat.cast_sub,Rat.cast_one]
      exact add_nonneg (mul_nonneg hL (sq_nonneg _)) (mul_nonneg hT (mul_nonneg (le_min
        (mul_nonneg hx (sub_nonneg.mpr (hxy.trans hy))) (mul_nonneg (hx.trans hxy) (sub_nonneg.mpr hy)))
        (by linarith only [hp,mul_le_of_le_one_right hC hy])))
    have hexp := (Real.exp_le_exp.mpr (show -(L:ℝ)*t^2-Y*t*(1-t)*((p:ℝ)-(C:ℝ)*t) ≤ -(phase T C p L x y:ℝ) by linarith only [hph])).trans
      (negExp_sound _ (by exact_mod_cast hph0))
    apply (h t ⟨ht0,ht1⟩).trans
    exact mul_le_mul hB hexp (Real.exp_pos _).le (div_nonneg (hY0.trans hU) (sub_nonneg.mpr hA1.le))
  have hh := intervalIntegral.integral_mono_on (μ:=volume) (hpn j) (cF.intervalIntegrable _ _)
    ((show Continuous (fun t : ℝ=>t*K) by fun_prop).intervalIntegrable _ _)
    (fun t ht=>mul_le_mul_of_nonneg_left (hloc t ht) (hx.trans ht.1))
  rw [intervalIntegral.integral_mul_const,integral_id] at hh
  apply hh.trans_eq
  dsimp only [P,K,E,x,y,step,node]; push_cast; ring

end Borcea.CompactLog

namespace Borcea
open BorceaVariance MeasureTheory Set

/-- Positive drift on the full inner annulus is impossible from derivative degree 6000. -/
theorem EndpointViolation.inner_positive_drift_6000 {m : ℕ} (hm : 6000≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ha : 1/10≤a) (hA : a≤1/5) (ζ : Fin m→ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (hμ : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re) : False := by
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
  have hs1 : s≤1 := by
    have hsum := Finset.sum_le_sum (s:=Finset.univ) (fun j (_ : j ∈ Finset.univ) => pow_le_pow_left₀ (norm_nonneg (q j)) (hq j) 2)
    rw [sum_sq_eq_card_mul_secondMoment hm0 q] at hsum
    simp at hsum
    exact (mul_le_mul_iff_right₀ hmp).mp (by change (m:ℝ)*secondMoment q≤(m:ℝ)*1; linarith only [hsum])
  have hp := v.radius_pos
  obtain ⟨hs,hAs⟩ := v.compact_inner_mass_floor (by omega) ha hA ζ hζ
  change 1-a^2≤s at hs
  change 99/1000≤a*s at hAs
  have hs0 : 24/25≤s := by nlinarith only [hs,pow_le_pow_left₀ hp.le hA 2]
  have hY0 : 59≤Y := by
    dsimp only [Y]
    nlinarith only [mul_le_mul hmR (mul_le_mul ha hAs (by norm_num) hp.le) (by norm_num) hmp.le]
  have hYL : 5760*a^2≤Y := by
    dsimp only [Y]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul hmR hs0 (by norm_num) hmp.le) (sq_nonneg a)]
  by_cases hlarge : 30000≤m
  · exact v.inner_positive_drift_30000 hlarge ha hA ζ hζ hμ
  have hYU : Y≤1200 := by
    have hmMax : (m:ℝ)≤30000 := by exact_mod_cast (show m≤30000 by omega)
    dsimp only [Y]
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul hmMax (pow_le_pow_left₀ hp.le hA 2)
      (sq_nonneg _) (by norm_num)) (show 0≤s by linarith only [hs0]),hs1]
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
  have radius {U A : ℝ} (hu : Y≤U) (hAU : U≤5760*A^2) (hAp : 0≤A) : a≤A := by
    by_contra! hh
    nlinarith only [hYL,hu,hAU,pow_lt_pow_left₀ hh hAp (by decide : (2:ℕ)≠0)]
  by_cases hlo : (mean q).re≤23/100*a*s
  · exact v.inner_moderate_drift_6000 hm ha hA ζ hζ hμ hlo
  by_cases hhi : (mean q).re≤7/20*a*s
  · have hdr : (mean q).re ≤ 7/20*a := by nlinarith only [hhi,mul_le_of_le_one_right hp.le hs1]
    have hB := (Real.log_le_iff_le_exp hpos).mpr (v.inner_derivative_log_six hm ha ζ hζ hdr)
    by_cases h68 : Y≤68
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [hY0])
        (by norm_num; exact h68) (by norm_num; apply radius (U:=68) h68 (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; linarith only [hlo]) CompactLog.cell_0_59
    by_cases h85 : Y≤85
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [h68])
        (by norm_num; exact h85) (by norm_num; apply radius (U:=85) h85 (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; linarith only [hlo]) CompactLog.cell_0_68
    by_cases h119 : Y≤119
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [h85])
        (by norm_num; exact h119) (by norm_num; apply radius (U:=119) h119 (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; linarith only [hlo]) CompactLog.cell_0_85
    by_cases h199 : Y≤199
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [h119])
        (by norm_num; exact h199) (by norm_num; apply radius (U:=199) h199 (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; linarith only [hlo]) CompactLog.cell_0_119
    by_cases h542 : Y≤542
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [h199])
        (by norm_num; exact h542) (by norm_num; linarith only [hA])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; linarith only [hlo]) CompactLog.cell_0_199
    exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [h542])
      (by norm_num; exact hYU) (by norm_num; linarith only [hA])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
      (by norm_num; linarith only [hlo]) CompactLog.cell_0_542
  · have hr : 77≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hmR])
    have H := v.median_derivative_product_cap (by omega) ζ hζ
    have hD : 1≤∏j,‖(a:ℂ)-ζ j‖ := Finset.one_le_prod fun j _=>(hfar j).le
    change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*(∏j,‖(a:ℂ)-ζ j‖))≤33/20 at H
    have hprod : ‖originProduct q a 1‖≤1/45 := by
      nlinarith only [H,mul_le_mul_of_nonneg_left (mul_le_mul hr hD zero_le_one (Real.sqrt_nonneg _)) hpos.le]
    have hB : Real.log ‖originProduct q a 1‖≤-(15/4) := by
      rw [Real.log_le_iff_le_exp hpos,Real.exp_neg,←one_div]
      apply hprod.trans (one_div_le_one_div_of_le (Real.exp_pos _) _)
      apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ)≠0) (by norm_num)
      rw [←Real.exp_nat_mul,show (4:ℕ)*(15/4:ℝ)=((15:ℕ):ℝ)*(1:ℝ) by norm_num,Real.exp_nat_mul (n:=15)]
      nlinarith only [pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [Real.exp_one_lt_d9] : Real.exp 1≤272/100) 15]
    by_cases h94 : Y≤94
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [hY0])
        (by norm_num; exact h94) (by norm_num; apply radius (U:=94) h94 (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; linarith only [hhi]) CompactLog.cell_1_59
    by_cases h183 : Y≤183
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [h94])
        (by norm_num; exact h183) (by norm_num; apply radius (U:=183) h183 (by norm_num) (by norm_num))
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; linarith only [hhi]) CompactLog.cell_1_94
    by_cases h461 : Y≤461
    · exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [h183])
        (by norm_num; exact h461) (by norm_num; linarith only [hA])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
        (by norm_num; linarith only [hhi]) CompactLog.cell_1_183
    exact cell _ _ _ _ _ _ (by norm_num) (by norm_num; linarith only [h461])
      (by norm_num; exact hYU) (by norm_num; linarith only [hA])
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num; exact hB)
      (by norm_num; linarith only [hhi]) CompactLog.cell_1_461

end Borcea


