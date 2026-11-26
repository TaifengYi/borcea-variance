import Borcea.LargeDegree
import BorceaVariance.ReciprocalAlgebra

/-! Product part of the logarithmic test in the common-exponent finite
checkers. The polynomial inequality uses integer powers and includes every
occurrence of a critical root. -/

namespace Borcea.FiniteExclusions

open BorceaVariance

/-- Exact exponentiated form of the first logarithmic rejection in native
test 3. The variable U bounds the empirical ordinary quadratic moment about
the centroid. -/
theorem product_test {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (hc : ∑ j, z j = 0) (hd : (rootPoly z).derivative.eval (z i) ≠ 0)
    (U : ℝ) (hU : (∑ j, ‖z j‖^2) / (n:ℝ) ≤ U) :
    let s := (((rootPoly z).derivative.roots.map (fun w => ((dist (z i) w)^2)⁻¹)).sum /
      (↑(n-1):ℝ))
    (n:ℝ)^2 ≤ (((n:ℝ)/(↑(n-1):ℝ)) * (U+‖z i‖^2) * s)^(n-1) := by
  classical
  let S := Finset.univ.erase i
  let T := ‖(rootPoly z).derivative.eval (z i)‖
  let s := ((rootPoly z).derivative.roots.map (fun w => ((dist (z i) w)^2)⁻¹)).sum /
    (↑(n-1):ℝ)
  let Y := (n:ℝ)/(↑(n-1):ℝ) * (U+‖z i‖^2)
  have hcard : S.card = n-1 := by simp [S]
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hmR : 0 < (↑(n-1):ℝ) := by exact_mod_cast (show 0<n-1 by omega)
  have hT : 0 < T := norm_pos_iff.mpr hd
  have prod : T^2 = ∏ j ∈ S, (dist (z i) (z j))^2 := by
    simp [T, derivative_eval_mark, norm_prod, dist_eq_norm, Finset.prod_pow, S]
  have erase : (∑ j ∈ S, dist (z i) (z j)^2) = ∑ j, dist (z i) (z j)^2 := by
    simpa [S] using (Finset.sum_erase_add Finset.univ (fun j => dist (z i) (z j)^2)
      (Finset.mem_univ i))
  have centered := QuadraticTangZhang.centered_sum_norm_sq z hc (z i) 1
  simp only [Complex.ofReal_one, one_mul, one_pow, ← dist_eq_norm] at centered
  have hsum : (∑ j ∈ S, dist (z i) (z j)^2)/(↑(n-1):ℝ) ≤ Y := by
    rw [erase, centered]
    dsimp [Y]
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hmR]
    linarith [(div_le_iff₀ hnR).mp hU]
  have hg := prod_le_mean_pow S (fun j => (dist (z i) (z j))^2)
    (by rw [hcard]; omega) (fun _ _ => sq_nonneg _)
  rw [hcard] at hg
  have hTy : T^2 ≤ Y^(n-1) := prod ▸ hg.trans
    (pow_le_pow_left₀ (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hmR.le) hsum _)
  have hrec := reciprocal_second_moment_lower hn z (z i)
  change ((T/(n:ℝ))^2)⁻¹ ≤ s^(n-1) at hrec
  have hrec' : (n:ℝ)^2/T^2 ≤ s^(n-1) := by simpa [div_pow] using hrec
  change (n:ℝ)^2 ≤ (Y*s)^(n-1)
  calc
    _ = ((n:ℝ)^2/T^2)*T^2 := (div_mul_cancel₀ _ (pow_ne_zero _ hT.ne')).symm
    _ ≤ s^(n-1)*Y^(n-1) := mul_le_mul hrec' hTy (sq_nonneg _)
      ((div_nonneg (sq_nonneg _) (sq_nonneg _)).trans hrec')
    _ = _ := (mul_comm _ _).trans (mul_pow Y s (n-1)).symm

theorem product_test_enum {n : ℕ} (hn : 2 ≤ n) (z : Fin n → ℂ) (i : Fin n)
    (a : ℝ) (hi : z i = (a:ℂ)) (hc : ∑ j, z j = 0)
    (hd : (rootPoly z).derivative.eval (z i) ≠ 0) (U : ℝ)
    (hU : (∑ j, ‖z j‖^2) / (n:ℝ) ≤ U) (ζ : Fin (n-1) → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    (n:ℝ)^2 ≤ (((n:ℝ)/(↑(n-1):ℝ)) * (U+a^2) * secondMoment (reciprocalFamily a ζ))^(n-1) := by
  have h := product_test hn z i hc hd U hU
  rw [← hζ, hi] at h
  simpa [List.map_ofFn, List.sum_ofFn, reciprocalFamily, secondMoment,
    QuadraticTangZhang.secondMoment, Complex.normSq_eq_norm_sq, dist_eq_norm,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Function.comp_def] using h

end Borcea.FiniteExclusions
