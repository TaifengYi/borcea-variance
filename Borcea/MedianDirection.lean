import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Projected subgradient of the sum of distances at a geometric median.
The quadratic upper estimate allows ordinary zeros at the median. -/

namespace Borcea

private theorem distance_quadratic_majorant (z : ℂ) (t : ℝ) (ht : 0 ≤ t) :
    ‖z - (t : ℂ)‖ ≤ ‖z‖ + t * (if z = 0 then 1 else 0) - t * (z.re / ‖z‖)
      + t ^ 2 * (2 * ‖z‖)⁻¹ := by
  classical
  by_cases hz : z = 0
  · simp [hz, abs_of_nonneg ht]
  have hn := norm_pos_iff.mpr hz
  have hsq : ‖z - (t : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * t * z.re + t ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  simp only [hz, ite_false, mul_zero, add_zero]
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * ‖z‖ by positivity)).mp
  have he : 2 * ‖z‖ * (‖z‖ - t * (z.re / ‖z‖) + t ^ 2 * (2 * ‖z‖)⁻¹) =
      2 * ‖z‖ ^ 2 - 2 * t * z.re + t ^ 2 := by field_simp
  rw [he]
  nlinarith [sq_nonneg (‖z - (t : ℂ)‖ - ‖z‖)]

private theorem median_direction_upper {n : ℕ} (z : Fin n → ℂ)
    (hm : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, ‖z j - c‖) :
    (∑ j, (z j).re / ‖z j‖) ≤ ∑ j, if z j = 0 then (1 : ℝ) else 0 := by
  classical
  let H := ∑ j, (z j).re / ‖z j‖
  let K := ∑ j, if z j = 0 then (1 : ℝ) else 0
  let A := ∑ j, (2 * ‖z j‖)⁻¹
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => by positivity
  have hbound (t : ℝ) (ht : 0 < t) : H - K ≤ t * A := by
    have h := (hm t).trans (Finset.sum_le_sum fun j _ => distance_quadratic_majorant (z j) t ht.le)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h
    change _ ≤ _ + t * K - t * H + t ^ 2 * A at h
    apply (mul_le_mul_iff_right₀ ht).mp
    nlinarith [h]
  by_contra! hh
  change K < H at hh
  have hp : 0 < A + 1 := by linarith
  let t := (H - K) / (A + 1)
  have ht : 0 < t := div_pos (sub_pos.mpr hh) hp
  have ht' : t * (A + 1) = H - K := div_mul_cancel₀ _ hp.ne'
  linarith [hbound t ht, show t * A + t = H - K by nlinarith [ht']]

/-- At a geometric median placed at zero, projected unit directions can be
assigned to the zero-radius occurrences so that the sum of projections vanishes. -/
theorem median_directions {n : ℕ} (z : Fin n → ℂ)
    (hm : ∀ c : ℂ, (∑ j, ‖z j‖) ≤ ∑ j, ‖z j - c‖) :
    ∃ x : Fin n → ℝ, (∀ i, |x i| ≤ 1) ∧
      (∀ i, z i ≠ 0 → x i = (z i).re / ‖z i‖) ∧ (∑ i, x i) = 0 := by
  classical
  let H := ∑ j, (z j).re / ‖z j‖
  let K := ∑ j, if z j = 0 then (1 : ℝ) else 0
  have hu : H ≤ K := median_direction_upper z hm
  have hm' (c : ℂ) : (∑ j, ‖-z j‖) ≤ ∑ j, ‖-z j - c‖ := by
    simpa [← norm_neg (_ - c), sub_neg_eq_add, add_comm] using hm (-c)
  have hl : -H ≤ K := by
    have h := median_direction_upper (fun j => -z j) hm'
    simpa [H, K, neg_div, Finset.sum_neg_distrib] using h
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => by split_ifs <;> norm_num
  have habs : |H| ≤ K := abs_le.mpr ⟨by linarith, hu⟩
  refine ⟨fun i => (z i).re / ‖z i‖ - (if z i = 0 then (1 : ℝ) else 0) * (H / K),
    ?_, ?_, ?_⟩
  · intro i
    by_cases hi : z i = 0
    · simp only [hi, ite_true, one_mul, Complex.zero_re, zero_div, zero_sub, abs_neg]
      by_cases hk : K = 0
      · simp [hk]
      · rw [abs_div, abs_of_nonneg hK, div_le_one (lt_of_le_of_ne hK (Ne.symm hk))]
        exact habs
    · simp only [hi, ite_false, zero_mul, sub_zero, abs_div, abs_norm,
        div_le_one (norm_pos_iff.mpr hi)]
      exact Complex.abs_re_le_norm _
  · intro i hi
    simp [hi]
  · rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    change H - K * (H / K) = 0
    by_cases hk : K = 0
    · have hH : H = 0 := by linarith
      simp [hH]
    · rw [mul_comm K, div_mul_cancel₀ _ hk, sub_self]

end Borcea
