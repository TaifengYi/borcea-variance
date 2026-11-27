import Borcea.EndpointMiddleUnitDeleted

namespace Borcea
open BorceaVariance MeasureTheory Set

theorem EndpointViolation.middle_positive_tail_unit {m : ℕ} (hm0 : 0<m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : a≤6) {b : ℝ} (hb : 0≤b) (hb1 : b≤1) (hba : b≤a)
    (hscale : 13/5*(∑j,(reciprocalFamily a ζ j).re)≤b*∑j,‖reciprocalFamily a ζ j‖^2)
    (hscale1 : 3*(∑j,(reciprocalFamily a ζ j).re)≤∑j,‖reciprocalFamily a ζ j‖^2)
    (hcst : b=a ∨ 196≤(∑j,‖reciprocalFamily a ζ j‖^2)*b^2)
    (hsize : 800≤∑j,‖reciprocalFamily a ζ j‖^2) :
    (∫u in b..a,u*directMajorant (reciprocalFamily a ζ) u 1)≤33/1000 := by
  rcases hcst with rfl | hcst
  · simp; norm_num
  let q := reciprocalFamily a ζ
  let W := ∑j,‖q j‖^2
  let R := ∑j,(q j).re
  let c := min a 1
  have hbc : b≤c := le_min hba hb1
  have hca : c≤a := min_le_left _ _
  have hc1 : c≤1 := min_le_right _ _
  have hw : 0≤W := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hq j : ‖q j‖≤1 := by
    have hj : ζ j ∈ (rootPoly z).derivative.roots := by rw [←hζ]; simp
    have hh := v.outside _ (Polynomial.isRoot_of_mem_roots hj)
    rw [v.mark_eq,dist_eq_norm] at hh
    exact (norm_inv _).trans_le (inv_le_one_of_one_le₀ hh.le)
  change 13/5*R≤b*W at hscale
  change 196≤W*b^2 at hcst
  have hle (u : ℝ) (hu : u∈Icc b c) :
      u*directMajorant q u 1≤(4/3)*(u*(W*3*Real.exp (-u^2*W/26))) := by
    have hu0 := hb.trans hu.1
    have h := middle_deleted_decay_unit q hq hu0 (hu.2.trans hc1)
      (v.segment_factor_budget hm0 ζ hζ hu0 (hu.2.trans hca))
    have hd := hscale.trans (mul_le_mul_of_nonneg_right hu.1 hw)
    have he := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hd hu0] :
      -(u^2*W-2*u*R)/6≤-u^2*W/26)
    change directMajorant q u 1≤W*4*Real.exp (-(u^2*W-2*u*R)/6) at h
    nlinarith only [mul_le_mul_of_nonneg_left (h.trans
      (mul_le_mul_of_nonneg_left he (show 0≤W*4 by positivity))) hu0]
  have hcont : Continuous (fun u : ℝ => u*directMajorant q u 1) := by unfold directMajorant; fun_prop
  have hi := intervalIntegral.integral_mono_on (μ:=volume) hbc (hcont.intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun u : ℝ => (4/3)*(u*(W*3*Real.exp (-u^2*W/26))))).intervalIntegrable _ _) hle
  rw [intervalIntegral.integral_const_mul] at hi
  have hg := middle_gaussian_tail_integral (W:=W) (b:=b) (a:=c) (by norm_num : (0:ℝ)<26)
  have he : Real.exp (-b^2*W/26)≤1/1650 := by
    have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
      (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) 7
    rw [←Real.exp_nat_mul] at hp; norm_num at hp
    have hh := mul_le_mul (by linarith only [hp] : 1040≤Real.exp 7)
      (Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ)≤1/2)) (by norm_num) (Real.exp_nonneg _)
    rw [←Real.exp_add] at hh
    rw [show -b^2*W/26=-(b^2*W/26) by ring,Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    exact (by linarith only [hh] : 1650≤Real.exp (7+1/2)).trans (Real.exp_le_exp.mpr (by linarith only [hcst]))
  have hl : (∫u in c..a,u*directMajorant q u 1)≤1/1000 := by
    by_cases h : a≤1
    · rw [show c=a from min_eq_left h]; simp
    · rw [show c=1 from min_eq_right (le_of_not_ge h)]
      have hT := v.middle_positive_tail_three hm0 ζ hζ ha (b:=1) (by norm_num) (le_of_not_ge h)
        (by simpa only [one_mul] using hscale1) (Or.inr (by simpa only [one_pow,mul_one] using hsize))
      apply hT.trans
      have hp := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤27/10)
        (by linarith only [Real.exp_one_gt_d9] : 27/10≤Real.exp 1) 12
      rw [←Real.exp_nat_mul] at hp; norm_num at hp
      rw [show (-800/42:ℝ)=-(800/42) by ring,Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      linarith only [hp,Real.exp_le_exp.mpr (by norm_num : (12:ℝ)≤800/42)]
  rw [←intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable b c) (hcont.intervalIntegrable c a)]
  linarith only [hl,hi,hg,he]

end Borcea
