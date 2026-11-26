import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

namespace Borcea

/-- Strict comparison with the quadratic mean at a center having unequal root distances. -/
theorem centered_cost_lt_quadratic {n : ℕ} (z : Fin n → ℂ) (c : ℂ) {p : ℝ}
    (hp : 0 < p) (hp2 : p < 2) {i j : Fin n} (hne : ‖z i - c‖ ≠ ‖z j - c‖) :
    (∑ k, ‖z k - c‖ ^ p) / (n : ℝ) < ((∑ k, ‖z k - c‖ ^ 2) / (n : ℝ)) ^ (p / 2) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast i.pos
  have hsq : ‖z i - c‖ ^ 2 ≠ ‖z j - c‖ ^ 2 := by
    intro he
    apply hne
    nlinarith [norm_nonneg (z i - c), norm_nonneg (z j - c)]
  have h := (Real.strictConcaveOn_rpow (by positivity : 0 < p / 2) (by linarith : p / 2 < 1)).lt_map_sum
    (t := Finset.univ) (w := fun _ : Fin n => (n : ℝ)⁻¹) (p := fun k => ‖z k - c‖ ^ 2)
    (by intros; positivity) (by simp [nsmul_eq_mul, hn.ne'])
    (by intro k _; exact sq_nonneg (‖z k - c‖ : ℝ))
    ⟨i, Finset.mem_univ _, j, Finset.mem_univ _, hsq⟩
  have hpow (k : Fin n) : (‖z k - c‖ ^ 2) ^ (p / 2) = ‖z k - c‖ ^ p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    congr 1
    norm_num
    ring
  simp only [smul_eq_mul, hpow, ← Finset.mul_sum] at h
  simpa only [div_eq_inv_mul] using h

/-- Unit quadratic moment strictly bounds the centered `p`-cost off a common circle. -/
theorem centered_cost_lt_one_of_quadratic_eq_one {n : ℕ} (z : Fin n → ℂ) {p : ℝ}
    (hp : 0 < p) (hp2 : p < 2) {i j : Fin n} (hne : ‖z i‖ ≠ ‖z j‖)
    (hU : (∑ k, ‖z k‖ ^ 2) / (n : ℝ) = 1) : (∑ k, ‖z k‖ ^ p) / (n : ℝ) < 1 := by
  have h := centered_cost_lt_quadratic z 0 hp hp2 (i := i) (j := j) (by simpa using hne)
  simpa only [sub_zero, hU, Real.one_rpow] using h

end Borcea
