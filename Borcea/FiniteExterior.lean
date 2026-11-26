import Borcea.CenteredMoment
import Borcea.Exterior

/-! The exterior radial test from the common-exponent checkers, deduced from
the close companion and the centered two-root moment. -/

namespace Borcea.FiniteExclusions

/-- A violating mark and its companion must satisfy the numerical radial budget. -/
theorem far_budget {n N : ℕ} (hn : 3 ≤ n) (hnN : n ≤ N) (z : Fin n → ℂ)
    (i : Fin n) (c : ℂ) (hcent : ∑ j, z j = 0)
    (hcost : ∑ j, dist (z j) c^(33/20:ℝ) < (n:ℝ))
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w)
    (A : ℝ) (hA : 2 ≤ A) (ha : A ≤ ‖z i‖) :
    A^(19/13:ℝ) + (A-2)^(19/13:ℝ) +
      ((N-2:ℕ):ℝ)^(-6/13:ℝ)*(2*A-2)^(19/13:ℝ) ≤ N := by
  obtain ⟨j, hji, hd⟩ := normalized_companion (by omega) z i c (by norm_num : (1:ℝ) ≤ 33/20) hcost hf
  rw [dist_eq_norm] at hd
  have hj : A-2 ≤ ‖z j‖ := by linarith [norm_sub_norm_le (z i) (z j)]
  have hsum := norm_add_le (z i+z j) (z i-z j)
  rw [show z i+z j+(z i-z j) = 2*z i by ring, norm_mul] at hsum
  norm_num at hsum
  have hpair : 2*A-2 ≤ ‖z i+z j‖ := by linarith
  have ht : 0 ≤ (19/13:ℝ) := by norm_num
  have hcoef := Real.rpow_le_rpow_of_nonpos
    (show 0 < ((n-2:ℕ):ℝ) by exact_mod_cast (show 0 < n-2 by omega))
    (show ((n-2:ℕ):ℝ) ≤ ((N-2:ℕ):ℝ) by exact_mod_cast Nat.sub_le_sub_right hnN 2)
    (by norm_num : (-6/13:ℝ) ≤ 0)
  have hp := MomentCertificate.ordinaryPair_sharpBudget hn z c hcent
    (by simpa only [dist_eq_norm] using hcost.le) hji
  apply le_trans _ (hp.trans (by exact_mod_cast hnN))
  exact add_le_add
    (add_le_add (Real.rpow_le_rpow (by linarith) ha ht)
      (Real.rpow_le_rpow (by linarith) hj ht))
    (mul_le_mul hcoef (Real.rpow_le_rpow (by linarith) hpair ht)
      (Real.rpow_nonneg (by linarith) _) (by positivity))

private theorem power_lower {d x b : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h : b^13*d^6 ≤ x^19) : b ≤ d^(-6/13:ℝ)*x^(19/13:ℝ) := by
  apply (pow_le_pow_iff_left₀ hb (by positivity) (by decide : (13:ℕ) ≠ 0)).mp
  rw [mul_pow, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_mul_natCast hx]
  norm_num [Real.rpow_neg hd.le]
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hd 6)]
  exact h

/-- In the first twenty degrees the exterior of radius five is empty. -/
theorem mark_lt_five {n : ℕ} (hn : 3 ≤ n) (hN : n ≤ 20) (z : Fin n → ℂ)
    (i : Fin n) (c : ℂ) (hcent : ∑ j, z j = 0) (hcost : ∑ j, dist (z j) c^(33/20:ℝ) < (n:ℝ))
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    ‖z i‖ < 5 := by
  by_contra! h
  have hf := far_budget hn hN z i c hcent hcost hf 5 (by norm_num) h
  have ha := @power_lower 1 5 (105/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := @power_lower 1 3 (49/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := @power_lower 18 8 (55/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at ha hb hf
  linarith

/-- In degrees up to 35 the exterior of radius seven is empty. -/
theorem mark_lt_seven {n : ℕ} (hn : 3 ≤ n) (hN : n ≤ 35) (z : Fin n → ℂ)
    (i : Fin n) (c : ℂ) (hcent : ∑ j, z j = 0) (hcost : ∑ j, dist (z j) c^(33/20:ℝ) < (n:ℝ))
    (hf : ∀ w, (rootPoly z).derivative.eval w = 0 → 1 ≤ dist (z i) w) :
    ‖z i‖ < 7 := by
  by_contra! h
  have hf := far_budget hn hN z i c hcent hcost hf 7 (by norm_num) h
  have ha := @power_lower 1 7 (1718/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hb := @power_lower 1 5 (105/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc := @power_lower 33 12 (752/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at ha hb hf
  linarith

end Borcea.FiniteExclusions
