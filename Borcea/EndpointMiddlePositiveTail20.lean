import Borcea.EndpointMiddleScaledCore
import Borcea.EndpointMiddleSignedWindow

namespace Borcea
open BorceaVariance MeasureTheory Set

theorem EndpointViolation.middle_positive_tail_three {m : ℕ} (hm0 : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha6 : a≤6) {b : ℝ} (hb0 : 0≤b) (hba : b≤a)
    (hscale : 3*(∑ j,(reciprocalFamily a ζ j).re)≤b*∑ j,‖reciprocalFamily a ζ j‖^2)
    {T : ℝ} (hcst : b=a ∨ T≤(∑ j,‖reciprocalFamily a ζ j‖^2)*b^2) :
    (∫u in b..a,u*directMajorant (reciprocalFamily a ζ) u 1)≤63*Real.exp (-T/42) := by
  rcases hcst with rfl | hcst
  · simp; positivity
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let R := ∑j,(q j).re
  have hw : 0≤W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hh := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    rw [v.mark_eq,dist_eq_norm] at hh
    exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ hh.le)
  change 3*R≤b*W at hscale
  change T≤W*b^2 at hcst
  have hdec (u : ℝ) (hu : b≤u) : 1/3*(u^2*W) ≤ u^2*W-2*u*R := by
    have he := hscale.trans (mul_le_mul_of_nonneg_right hu hw)
    nlinarith only [mul_le_mul_of_nonneg_left he (hb0.trans hu)]
  have hlate (u : ℝ) (hu : u∈Icc b a) : u*directMajorant q u 1 ≤ u*(W*3*Real.exp (-u^2*W/42)) := by
    have hu0 := hb0.trans hu.1
    have h := compact_deleted_decay q hq hu0 (hu.2.trans ha6) (v.segment_factor_budget hm0 ζ hζ hu0 hu.2)
    change _≤W*3*Real.exp (-(u^2*W-2*u*R)/14) at h
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hdec u hu.1])) (by positivity))) hu0
  have hc : Continuous (fun u : ℝ => u*directMajorant q u 1) := by unfold directMajorant; fun_prop
  have htail := (intervalIntegral.integral_mono_on (μ:=volume) hba (hc.intervalIntegrable b a)
    ((by fun_prop : Continuous (fun u : ℝ => u*(W*3*Real.exp (-u^2*W/42)))).intervalIntegrable _ _) hlate).trans
    (middle_gaussian_tail_integral (by norm_num : (0:ℝ)<42))
  have he : Real.exp (-b^2*W/42)≤Real.exp (-T/42) := Real.exp_le_exp.mpr (by linarith only [hcst])
  linarith only [he,htail]

theorem EndpointViolation.middle_lower_degree_cost {m : ℕ} (hm : 20000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 1/10≤a) (ha6 : a≤6) :
    89/100≤∫u in (0:ℝ)..a,u*directMajorant (reciprocalFamily a ζ) u 1 := by
  let q := reciprocalFamily a ζ
  let s := secondMoment q
  let D := ∏ j, ‖(a:ℂ)-ζ j‖
  have hm0 : 0<m := by omega
  have hmR : 20000≤(m:ℝ) := by exact_mod_cast hm
  have hp := v.radius_pos
  have hsf : 1/(1+a)^2≤s := by
    have lo := v.floor; rw [←hζ,v.mark_eq] at lo
    simpa [s,q,secondMoment,QuadraticTangZhang.secondMoment,reciprocalFamily,List.sum_ofFn,
      Function.comp_def,Complex.normSq_eq_norm_sq,dist_eq_norm,←inv_pow] using lo
  have hs := lt_of_lt_of_le (by positivity : 0<1/(1+a)^2) hsf
  have hY : 160≤a^2*((m:ℝ)*s) := by
    have h1 : 1+a≤11*a := by linarith only [ha]
    have h2 := pow_le_pow_left₀ (show 0≤1+a by positivity) h1 2
    have h3 := (div_le_iff₀ (by positivity)).mp hsf
    have hf : 1/121≤a^2*s := by nlinarith only [h3,mul_le_mul_of_nonneg_right h2 hs.le]
    nlinarith only [mul_le_mul hmR hf (by norm_num) (by positivity : 0≤(m:ℝ))]
  have hfar j : 1 < ‖(a:ℂ)-ζ j‖ := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    simpa only [v.mark_eq,dist_eq_norm] using v.outside _ (Polynomial.isRoot_of_mem_roots hj)
  have hM0 := Finset.prod_nonneg (s:=Finset.univ) (fun j _ => norm_nonneg (z j))
  have hr := QuadraticTangZhang.norm_meanComplex_le_one hm0 q (secondMoment_reciprocal_lt_one hm0 a ζ hfar).le
  have hc := physical_joint_product_bound hm0 z i v.mark_eq q (le_refl _)
  have hdets : (∏j,‖z j‖)*(Real.sqrt s)^m≤1/11 := by
    have hx := v.middle_determinants_scaled (by omega) ha6 ζ hζ (c:=160) (by linarith only [hmR]) hY
    have he : (121:ℝ)≤Real.exp 5 := by
      have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
        (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) 5
      rw [←Real.exp_nat_mul] at hh; norm_num at hh; linarith only [hh]
    norm_num at hx
    rw [Real.exp_neg,←one_div] at hx
    apply (sq_le_sq₀ (mul_nonneg hM0 (pow_nonneg (Real.sqrt_nonneg s) m)) (by norm_num)).mp
    exact hx.trans ((one_div_le_one_div_of_le (by norm_num) he).trans_eq (by norm_num))
  have hCore : ‖(a:ℂ)*mean q*jointProduct (fun k => z (i.succAbove k)) q‖≤1/11 := by
    apply hc.trans
    exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hM0 hr)
      (pow_nonneg (Real.sqrt_nonneg _) _)).trans hdets
  have hD : 1≤D := Finset.one_le_prod fun j _ => (hfar j).le
  have hroot : 140≤Real.sqrt ((m:ℝ)+1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith only [hmR])
  have hB := v.median_derivative_product_cap (by omega) ζ hζ
  change ‖originProduct q a 1‖*(Real.sqrt ((m:ℝ)+1)*D) ≤ 33/20 at hB
  have hP : ‖originProduct q a 1‖ ≤ 1/80 := by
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

end Borcea
