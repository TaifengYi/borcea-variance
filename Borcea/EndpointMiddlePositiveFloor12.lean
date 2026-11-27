import Borcea.EndpointMiddlePositiveTail15

namespace Borcea
open BorceaVariance MeasureTheory Set

theorem EndpointViolation.middle_ten_cost {m : ℕ} (hm : 10000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hscale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    33/40≤∫u in (0:ℝ)..a,u*directMajorant (reciprocalFamily a ζ) u 1 := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let D := ∏ j, ‖(a:ℂ)-ζ j‖
  have hm0 : 0<m := by omega
  have hmp : 0<(m:ℝ) := by exact_mod_cast hm0
  have hmR : 10000≤(m:ℝ) := by exact_mod_cast hm
  have hp := v.radius_pos
  have hsf : 1/(1+a)^2≤s := by
    have lo := v.floor; rw [←hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs := lt_of_lt_of_le (by positivity : 0<1/(1+a)^2) hsf
  have hfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hM0 := Finset.prod_nonneg (s:=Finset.univ) (fun j _ => norm_nonneg (z j))
  have hr := QuadraticTangZhang.norm_meanComplex_le_one hm0 q (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hc := physical_joint_product_bound hm0 z i v.mark_eq q (le_refl _)
  have hdets : (∏j,‖z j‖)*(Real.sqrt s)^m≤1/4 := by
    have hY (h99 : 99/100≤s) : 96≤a^2*((m:ℝ)*s) := by
      nlinarith only [mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/10) ha 2)
        (mul_le_mul hmR h99 (by norm_num) hmp.le) (by norm_num) (sq_nonneg a)]
    have hx : ((∏j,‖z j‖)*(Real.sqrt s)^m)^2≤Real.exp (-(96/32)) := by
      by_cases h99 : 99/100≤s
      · exact v.middle_determinants_scaled (by omega) ha6 ζ hζ (c:=96) (by linarith only [hmR]) (hY h99)
      have hrad := radial_product_exponential (by omega : 0<m+1) (fun j => ‖z j‖) (fun _ => norm_nonneg _) v.total
      have hdet : (∏j,‖z j‖)^2≤1 := hrad.trans ((Real.exp_le_exp.mpr
        (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (Nat.cast_nonneg _)) (sq_nonneg _)) (by norm_num))).trans_eq Real.exp_zero)
      have hsP := pow_le_pow_left₀ hs.le (show s≤Real.exp (s-1) by linarith only [Real.add_one_le_exp (s-1)]) m
      rw [←Real.exp_nat_mul] at hsP
      rw [mul_pow,←pow_mul,Nat.mul_comm m 2,pow_mul,Real.sq_sqrt hs.le]
      apply (mul_le_of_le_one_left (pow_nonneg hs.le _) hdet).trans
      apply hsP.trans (Real.exp_le_exp.mpr _)
      nlinarith only [mul_le_mul_of_nonneg_right (le_of_not_ge h99) hmp.le,hmR]
    have he : (16:ℝ)≤Real.exp (96/32) := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
        (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) 3
      rw [←Real.exp_nat_mul] at hh; norm_num at hh
      norm_num; linarith only [hh]
    rw [Real.exp_neg,←one_div] at hx
    apply (sq_le_sq₀ (mul_nonneg hM0 (pow_nonneg (Real.sqrt_nonneg s) m)) (by norm_num)).mp
    exact hx.trans ((one_div_le_one_div_of_le (by norm_num) he).trans_eq (by norm_num))
  have hnorm : ‖mean q‖≤3/5 := by
    obtain ⟨_,_,_,_,_,_,h⟩ := v.gaussian_reciprocal_moments hm0 ζ hζ
    have hmean := sum_eq_card_mul_mean hm0 q
    change a*‖∑j,q j‖^2≤2*(m:ℝ)*(∑j,q j).re at h
    rw [hmean,norm_mul,Complex.norm_natCast,Complex.mul_re] at h
    simp only [Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero] at h
    change 6*(mean q).re≤a*s at hscale
    have hs1 := (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
    have hh : a*‖mean q‖^2≤2*(mean q).re := by
      apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hmp)).mp
      nlinarith only [h]
    have hh' : ‖mean q‖^2≤1/3 := by
      apply (mul_le_mul_iff_left₀ hp).mp
      nlinarith only [hh,hscale,mul_le_mul_of_nonneg_left hs1 hp.le]
    nlinarith only [hh',sq_nonneg (‖mean q‖-3/5)]
  have hCore : ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖≤3/20 := by
    apply hc.trans
    nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnorm hM0) (pow_nonneg (Real.sqrt_nonneg s) m),hdets]
  have hD : 1≤D := Finset.one_le_prod fun j _ => (hfar j).le
  have hroot : 100≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hmR])
  have hB := v.median_derivative_product_cap (by omega) ζ hζ
  change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D) ≤ 33/20 at hB
  have hP : ‖originProduct q a 1‖ ≤ 1/60 := by
    nlinarith only [hB,mul_le_mul_of_nonneg_left (mul_le_mul hroot hD zero_le_one
      (Real.sqrt_nonneg _)) (norm_nonneg (originProduct q a 1))]
  have hJ := origin_core_integral_bound q a _ (physical_origin_identity z i v.mark_eq v.simple ζ hζ) hCore
  push_cast at hJ
  have hrat : (m:ℝ)/((m:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have h := norm_add_le (originProduct q a 1+(m:ℂ)*(a:ℂ)*mean q*(∫ t in (0:ℝ)..1, originProduct q a t)) (originRemainder q a)
  rw [differential_identity hm0 q a,norm_one] at h
  have h₂ := norm_add_le (originProduct q a 1) ((m:ℂ)*(a:ℂ)*mean q*(∫ t in (0:ℝ)..1, originProduct q a t))
  rw [←compact_rescale_majorant]
  linarith only [h,h₂,hP,hJ,hrat,originRemainder_norm_le_direct_integral q a]

theorem EndpointViolation.middle_twelve_cost {m : ℕ} (hm : 12000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) (hscale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) :
    33/40≤∫u in (0:ℝ)..a,u*directMajorant (reciprocalFamily a ζ) u 1 :=
  v.middle_ten_cost (by omega) ζ hζ ha ha6 hscale

end Borcea
