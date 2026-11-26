import BorceaVariance.Integral.Majorants
import Borcea.CriticalBudget


namespace Borcea

open BorceaVariance

private theorem centroid_factor_point (a : ℝ) (ha : 0≤a) (z : ℂ)
    (hfar : 1≤‖(a:ℂ)-z‖) :
    let q := ((a:ℂ)-z)⁻¹
    a^2*‖q‖^2 ≤ 2*a*z.re + 4*a*‖z‖ + 2 - (4*a+2)*(‖z‖*‖q‖) := by
  let q := ((a:ℂ)-z)⁻¹
  have hq : ‖q‖≤1 := by dsimp [q]; rw [norm_inv]; exact inv_le_one_of_one_le₀ hfar
  have hden : (a:ℂ)-z ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le hfar).ne'
  have hmul : ‖(a:ℂ)-z‖^2 * ‖q‖^2 = 1 := by
    rw [← mul_pow,← norm_mul]; simp [q,hden]
  have hsquare : ‖(a:ℂ)-z‖^2 = a^2-2*a*z.re+‖z‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,
      Complex.sub_im,Complex.ofReal_im]
    ring
  rw [hsquare] at hmul
  have hre := (abs_le.mp (Complex.abs_re_le_norm z)).1
  have hdef : z.re*(‖q‖^2-1) ≤ 2*‖z‖*(1-‖q‖) := by
    have hq2 := pow_le_pow_left₀ (norm_nonneg q) hq 2
    nlinarith only [mul_nonneg (show 0≤z.re+‖z‖ by linarith) (show 0≤1-‖q‖^2 by linarith),
      mul_nonneg (norm_nonneg z) (sq_nonneg (1-‖q‖))]
  dsimp only
  change a^2*‖q‖^2 ≤ _
  nlinarith only [hmul,mul_le_mul_of_nonneg_left hdef ha,sq_nonneg (‖z‖*‖q‖-1)]

/-- Centering and a first-moment budget force a factor-mean gap proportional
to the reciprocal second moment. -/
theorem centroid_factor_gap {m : ℕ} (hm : 0 < m) (a : ℝ) (ha : 0 ≤ a) (ζ : Fin m → ℂ)
    (hc : ∑ j, ζ j = 0) (h₁ : ∑ j, ‖ζ j‖ ≤ (m:ℝ))
    (hfar : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) :
    a^2*secondMoment (reciprocalFamily a ζ) ≤
      (4*a+2)*(1-factorMean (reciprocalFamily a ζ) a 1) := by
  let q := reciprocalFamily a ζ
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hc' : ∑ j, (ζ j).re = 0 := by simpa only [Complex.re_sum,Complex.zero_re] using congrArg Complex.re hc
  have hpoint (j : Fin m) := centroid_factor_point a ha (ζ j) (hfar j)
  change ∀ j, a^2*‖q j‖^2 ≤ 2*a*(ζ j).re + 4*a*‖ζ j‖ + 2 - (4*a+2)*(‖ζ j‖*‖q j‖) at hpoint
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => hpoint j)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hc',mul_zero,zero_add,
    sum_sq_eq_card_mul_secondMoment hm] at h
  have hne (j : Fin m) : (a:ℂ)-ζ j ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans_le (hfar j)).ne'
  have he (j : Fin m) : (1:ℂ)-(a:ℂ)*q j = -(ζ j*q j) := by
    linear_combination reciprocal_product_identity a ζ hne j
  have hfac : (m:ℝ)*factorMean q a 1 = ∑ j, ‖ζ j‖*‖q j‖ := by
    simp only [factorMean,Complex.ofReal_one,mul_one,he,norm_neg,norm_mul,mul_div_cancel₀ _ hmp.ne']
  change a^2*secondMoment q ≤ _
  apply (mul_le_mul_iff_right₀ hmp).mp
  rw [← hfac] at h
  nlinarith only [h,mul_le_mul_of_nonneg_left h₁ (by linarith : 0≤4*a)]

/-- First-moment and centering hypotheses for the reciprocal gap follow
from the ordinary trial cost at 33/20. -/
theorem critical_center_and_l1_33_20 {m : ℕ} (hm : 0 < m)
    (z : Fin (m+1) → ℂ) (c : ℂ) (hz : ∑ j, z j = 0)
    (hcost : ∑ j, ‖z j-c‖^(33/20:ℝ) ≤ ↑(m+1))
    (ζ : Fin m → ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots) :
    (∑ j, ζ j = 0) ∧ (∑ j, ‖ζ j‖ ≤ (m:ℝ)) := by
  have hn : 2 ≤ m+1 := by omega
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hmp : 0 < ((m+1:ℕ):ℝ) := by positivity
  have hzroots : (rootPoly z).roots.sum = 0 := by rw [rootPoly_roots_eq,Multiset.sum_coe,List.sum_ofFn,hz]
  have hcent := critical_root_sum_zero (rootPoly z) (by simpa [rootPoly] using hn) hzroots
  rw [← hζ] at hcent
  have ht := MomentCertificate.sharpCenteredMoment_budget z c hz hcost
  have h := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin (m+1) => ((m+1:ℕ):ℝ)⁻¹) (fun j => ‖z j‖) (by intros; positivity)
    (by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_inv_cancel₀ hmp.ne']) (by intros; exact norm_nonneg _) (by norm_num : (1:ℝ) ≤ 19/13)
  simp only [← div_eq_inv_mul,← Finset.sum_div] at h
  have hfirst : (∑ j, ‖z j‖)/((m+1:ℕ):ℝ) ≤ 1 := by
    by_contra! hlarge
    exact (h.trans ((div_le_one hmp).mpr ht)).not_gt (Real.one_lt_rpow hlarge (by norm_num))
  have hh := critical_convex_average hn z (convexOn_norm (convex_univ : Convex ℝ (Set.univ : Set ℂ)))
    (fun _ => Set.mem_univ _) (Set.mem_univ _) norm_zero
  have hu := hh.trans hfirst
  rw [← hζ] at hu
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at hu
  exact ⟨by simpa only [Multiset.sum_coe,List.sum_ofFn] using hcent,(div_le_one hmR).mp hu⟩

theorem physical_centroid_factor_gap {m : ℕ} (hm : 0 < m) (z : Fin (m+1) → ℂ)
    (c : ℂ) (hz : ∑ j, z j = 0) (hcost : ∑ j, ‖z j-c‖^(33/20:ℝ) ≤ ↑(m+1))
    (a : ℝ) (ha : 0 ≤ a) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ) = (rootPoly z).derivative.roots)
    (hfar : ∀ j, 1 ≤ ‖(a:ℂ)-ζ j‖) :
    a^2*secondMoment (reciprocalFamily a ζ) ≤
      (4*a+2)*(1-factorMean (reciprocalFamily a ζ) a 1) := by
  obtain ⟨hc,h₁⟩ := critical_center_and_l1_33_20 hm z c hz hcost ζ hζ
  exact centroid_factor_gap hm a ha ζ hc h₁ hfar

end Borcea