import Borcea.LargeAngularClosure

namespace Borcea

/-- The full first degree-300 Fock register cell, including both angular
sectors. Its radius endpoint is 1575/10000 in the continuation ledger. -/
theorem small_fock_first_packet {n : ℕ} (hn : 300 ≤ n) (hN : n ≤ 400)
    (z : Fin n → ℂ) (i : Fin n) (c : ℂ)
    (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d)
    (hnear : dist (z i) c ≤ (63/400) * ((∑ j, dist (z j) c)/n))
    {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i := by
  have hnR : (300:ℝ) ≤ n := by exact_mod_cast hn
  have hNR : (n:ℝ) ≤ 400 := by exact_mod_cast hN
  have hpN : (0:ℝ) < n := by linarith
  have hlog : (119/20:ℝ) ≤ Real.log 400 := by
    apply (Real.le_log_iff_exp_le (by norm_num)).mpr
    apply le_of_pow_le_pow_left₀ (by decide : (20:ℕ) ≠ 0) (by norm_num)
    rw [← Real.exp_nat_mul,show ((20:ℕ):ℝ)*(119/20)=(119:ℕ)*1 by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_d9.le 119).trans (by norm_num)
  have hlog' := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0:ℝ) < 400) hpN)
  rw [Real.log_div (by norm_num) hpN.ne'] at hlog'
  have he : 400/(n:ℝ) ≤ 1+(400-n)/300 := by
    rw [div_le_iff₀ hpN]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hNR) (sub_nonneg.mpr hnR)]
  apply large_degree_inner_markedBound (by omega) _ z i c hm hnear hp
  linarith only [hlog,hlog',he,hNR]

end Borcea
