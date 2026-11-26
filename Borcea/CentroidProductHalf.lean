import Borcea.QuadraticClearance
import Borcea.CriticalBudget
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Borcea
open BorceaVariance

/-- Above product one half the total ordinary quadratic excess is at most one.
This bound is uniform in the degree. -/
theorem centroid_product_half_cap {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ j, z j = 0) (hc : ∑ j, ‖z j-c‖^(33/20:ℝ) ≤ n)
    (hM : 1/2 ≤ ∏ j, ‖z j‖) :
    (∑ j, ‖z j‖^2)/(n:ℝ) ≤ 1+1/(n:ℝ) := by
  have hprod : ‖(rootPoly z).eval 0‖ = ∏ j, ‖z j‖ := by
    simp [rootPoly,Polynomial.eval_prod]
  have he : (16:ℝ) ≤ Real.exp 3 := by
    rw [show (3:ℝ)=(3:ℕ)*1 by norm_num, Real.exp_nat_mul]
    apply le_trans (by norm_num : (16:ℝ) ≤ (27/10)^3)
    apply pow_le_pow_left₀ (by norm_num)
    linarith [Real.exp_one_gt_d9]
  have hcap : (4:ℝ)*Real.exp (1-4) ≤ (1/2)^2 := by
    rw [show (1:ℝ)-4= -3 by norm_num,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith
  have h := product_slab_variance_33_20 hn z c hz hc (L:=1/2) (X:=4) (by norm_num)
    (by norm_num) (by rwa [hprod]) (by norm_num) (Or.inr hcap)
  have hlog : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]; norm_num
  have hhalf : Real.log (1/2) = -Real.log 2 := by rw [Real.log_div] <;> norm_num
  have hp : (4:ℝ)^(26/19:ℝ) ≤ 667/100 := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _) (by norm_num)
      (by decide : (19:ℕ)≠0)).mp
    rw [← Real.rpow_mul_natCast (by norm_num : 0 ≤ (4:ℝ))]
    norm_num
  have hg : 0 < logDeficit 4 := by
    unfold logDeficit; rw [hlog]; linarith [Real.log_two_lt_d9]
  have ratio : powerDeficit (26/19) 4/logDeficit 4 ≤ 97/100 := by
    apply (div_le_iff₀ hg).mpr
    unfold powerDeficit logDeficit
    rw [hlog]
    linarith [Real.log_two_lt_d9]
  have haux : 0 ≤ -(19/13:ℝ)*Real.log (1/2) := by
    rw [hhalf]; nlinarith [Real.log_two_gt_d9]
  have hconst := mul_le_mul_of_nonneg_right ratio haux
  rw [hhalf] at hconst h
  apply h.trans
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [hconst,Real.log_two_lt_d9]

/-- The critical quadratic moment is below one on the same product range. -/
theorem critical_product_half_cap {m : ℕ} (hm : 0<m) (z : Fin (m+1) → ℂ) (c : ℂ)
    (hz : ∑ j, z j = 0) (hc : ∑ j, ‖z j-c‖^(33/20:ℝ) ≤ (m+1:ℕ))
    (hM : 1/2 ≤ ∏ j, ‖z j‖) (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    secondMoment ζ < 1 := by
  have hU := centroid_product_half_cap (by omega) z c hz hc hM
  have hcent : (rootPoly z).roots.sum = 0 := by rw [rootPoly_roots_eq,Multiset.sum_coe,List.sum_ofFn,hz]
  have h := critical_quadratic_gap (by omega : 2 ≤ m+1) z hcent
  rw [rootPoly_roots_eq,← hζ] at h
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at h hU
  let U := (∑ j,‖z j‖^2)/((m:ℝ)+1)
  change U ≤ 1+1/((m:ℝ)+1) at hU
  change (∑ j,‖ζ j‖^2)/(m:ℝ) ≤ U-U/(m:ℝ) at h
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have h1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hx : U-U/(m:ℝ) < 1 := by
    rw [sub_div' hmp.ne',div_lt_iff₀ hmp]
    have := mul_le_mul_of_nonneg_right hU (sub_nonneg.mpr h1)
    have hh : (1+1/((m:ℝ)+1))*((m:ℝ)-1) < m := by
      field_simp
      linarith
    nlinarith only [this.trans_lt hh]
  simpa [secondMoment,QuadraticTangZhang.secondMoment,Complex.normSq_eq_norm_sq] using h.trans_lt hx

end Borcea
