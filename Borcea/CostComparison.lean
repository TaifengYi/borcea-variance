import Borcea.Monotonicity
import QuadraticTangZhang.CenteredRemainder

namespace Borcea

/-- A strict unit-cost constraint at a larger exponent implies the strict
constraint at every smaller positive exponent for the same trial center. -/
theorem trial_cost_mono_unit {n : ℕ} (hn : 0 < n) {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j) (hcost : (∑ j, (x j)^q) < n) :
    (∑ j, (x j)^p) < n := by
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have he : 1 ≤ q/p := (one_le_div hp).2 hpq
  have J := Real.rpow_arith_mean_le_arith_mean_rpow Finset.univ
    (fun _ : Fin n => (n:ℝ)⁻¹) (fun j => x j ^p) (by intros; positivity)
    (by simp [nsmul_eq_mul,hnR.ne']) (fun j _ => Real.rpow_nonneg (hx j) _) he
  have pp (j : Fin n) : ((x j)^p)^(q/p) = (x j)^q := by
    rw [← Real.rpow_mul (hx j), show p*(q/p)=q by field_simp]
  simp only [pp,← div_eq_inv_mul,← Finset.sum_div] at J
  by_contra! hbad
  have h := Real.one_le_rpow ((one_le_div hnR).2 hbad) (by linarith : 0 ≤ q/p)
  exact ((div_lt_one hnR).2 hcost).not_ge (h.trans J)

/-- The simple dimension-dependent cap needed to extend the five-thirds
exterior proof past the end of the supplied register. -/
theorem fiveThirds_variance_le_three {n : ℕ} (hn : 0 < n) (hN : n ≤ 243)
    (z : Fin n → ℂ) (c : ℂ) (hz : ∑ j, z j = 0)
    (hcost : (∑ j, dist (z j) c^(5/3:ℝ)) ≤ n) :
    (∑ j, ‖z j‖^2)/(n:ℝ) ≤ 3 := by
  have hN' : (n:ℝ) ≤ 243 := by exact_mod_cast hN
  have cap (j : Fin n) : dist (z j) c^(1/3:ℝ) ≤ 3 := by
    have one := Finset.single_le_sum (fun k _ => Real.rpow_nonneg (dist_nonneg (x := z k) (y := c)) (5/3:ℝ))
      (Finset.mem_univ j)
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg dist_nonneg (1/3:ℝ)) (by norm_num) (by decide : 5 ≠ 0)).mp
    rw [← Real.rpow_mul_natCast dist_nonneg]
    norm_num
    exact (one.trans hcost).trans hN'
  have hpoint (j) : dist (z j) c^2 ≤ 3*dist (z j) c^(5/3:ℝ) := by
    have h := mul_le_mul_of_nonneg_right (cap j)
      (Real.rpow_nonneg (show 0 ≤ dist (z j) c from dist_nonneg) (5/3:ℝ))
    rw [← Real.rpow_add_of_nonneg dist_nonneg (by norm_num) (by norm_num)] at h
    norm_num at h
    exact h
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpoint j)
  rw [← Finset.mul_sum] at hsum
  have hc := QuadraticTangZhang.centered_sum_norm_sq z hz c 1
  simp only [Complex.ofReal_one,one_mul,one_pow,← dist_eq_norm,dist_comm c] at hc
  apply (div_le_iff₀ (by exact_mod_cast hn : 0 < (n:ℝ))).2
  nlinarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (sq_nonneg ‖c‖)]

end Borcea
