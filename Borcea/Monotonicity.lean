import Borcea.Definitions
import Mathlib.Analysis.MeanInequalitiesPow

namespace Borcea

/-- The same critical point works at every higher exponent, for the given center. -/
theorem MarkedBound.mono {n : ℕ} {z : Fin n → ℂ} {i : Fin n} {p q : ℝ}
    (h : MarkedBound p z i) (hp : 0 < p) (hpq : p ≤ q) : MarkedBound q z i := by
  intro c
  obtain ⟨w, hw, hdist⟩ := h c
  refine ⟨w, hw, ?_⟩
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast i.pos.ne'
  have hratio : 1 ≤ q / p := (one_le_div hp).2 hpq
  have hmul : p * (q / p) = q := by field_simp
  have pow_pow (x : ℝ) (hx : 0 ≤ x) : (x ^ p) ^ (q / p) = x ^ q := by
    rw [← Real.rpow_mul hx, hmul]
  have jensen := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin n => (n : ℝ)⁻¹) (fun j => dist (z j) c ^ p)
    (by intros; positivity) (by simp [nsmul_eq_mul, hn])
    (by intros; positivity) hratio
  simp only [← Finset.mul_sum, pow_pow _ dist_nonneg] at jensen
  rw [← pow_pow _ dist_nonneg]
  calc
    _ ≤ ((∑ j, dist (z j) c ^ p) / (n : ℝ)) ^ (q / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg _) hdist (by linarith)
    _ ≤ _ := by simpa only [div_eq_inv_mul] using jensen

theorem DegreeBound.mono {n : ℕ} {p q : ℝ} (h : DegreeBound n p)
    (hp : 0 < p) (hpq : p ≤ q) : DegreeBound n q :=
  fun z i => (h z i).mono hp hpq

theorem allDegreeUpperRange_iff :
    AllDegreeUpperRange ↔ ∀ n : ℕ, 2 ≤ n → DegreeBound n (33 / 20) := by
  constructor
  · exact fun h n hn => h n _ hn le_rfl
  · exact fun h n _ hn hp => (h n hn).mono (by norm_num) hp

theorem largeDegreeRange_iff_endpoint : LargeDegreeRange ↔ LargeDegreeEndpoint := by
  constructor
  · exact fun h n hn => h n _ hn le_rfl
  · exact fun h n _ hn hp => (h n hn).mono zero_lt_one hp

end Borcea
