import Borcea.QuadraticClearance
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Borcea.FiniteCells

private theorem deficit_ratio_sixteen : powerDeficit (26/19) 16 / logDeficit 16 ≤ 2 := by
  have hlog : Real.log 16 ≤ 28/10 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hpow : (16:ℝ)^(26/19:ℝ) ≤ 45 := by
    apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by norm_num) _)
      (by norm_num : (0:ℝ) ≤ 45) (by decide : (19:ℕ) ≠ 0)).mp
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hpos : 0 < logDeficit 16 := by unfold logDeficit; linarith
  apply (div_le_iff₀ hpos).2
  unfold powerDeficit logDeficit
  linarith

private theorem sixteen_exponential : (16:ℝ)*Real.exp (1-16) ≤ (1/32)^2 := by
  have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
    (show 2 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 15
  rw [show (1:ℝ)-16 = -(15*1) by norm_num,Real.exp_neg,
    show (15:ℝ)*1 = (15:ℕ)* (1:ℝ) by norm_num,Real.exp_nat_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ (pow_pos (Real.exp_pos _) _)]
  norm_num at h ⊢
  linarith

/-- The same dyadic product certificate works in every positive degree. -/
theorem dyadic_slab {n : ℕ} (hn : 0 < n) {z : Fin n → ℂ} (c : ℂ) (hz : ∑ j, z j = 0)
    (hc : ∑ j, ‖z j-c‖^(33/20:ℝ) ≤ n) (k : ℕ) (hk : k ≤ 5)
    (hM : (2:ℝ)⁻¹^k ≤ ‖(rootPoly z).eval 0‖) :
    (∑ j, ‖z j‖^2)/(n:ℝ) ≤ 1+(k:ℝ)*(21/10)/(n:ℝ) := by
  let L := (2:ℝ)⁻¹^k
  have hL : 0 < L := by dsimp [L]; positivity
  have hL1 : L ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hL32 : 1/32 ≤ L := by
    have hp := pow_le_pow_of_le_one (by norm_num : 0 ≤ (2:ℝ)⁻¹) (by norm_num) hk
    norm_num at hp
    simpa [L,one_div] using hp
  have bound := product_slab_variance_33_20 (n := n) hn z c hz hc hL hL1 hM
    (X := 16) (by norm_num) (Or.inr (sixteen_exponential.trans
      (pow_le_pow_left₀ (by norm_num) hL32 2)))
  norm_num only [Nat.cast_ofNat] at bound
  have hlog : -(19/13:ℝ)*Real.log L = (19/13)*(k:ℝ)*Real.log 2 := by
    dsimp [L]
    rw [Real.log_pow,Real.log_inv]
    ring
  have hcoef : 0 ≤ -(19/13:ℝ)*Real.log L :=
    mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos hL.le hL1)
  have hr := mul_le_mul_of_nonneg_right deficit_ratio_sixteen hcoef
  rw [hlog] at hr
  rw [hlog] at bound
  have hh := mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_lt_d9) (Nat.cast_nonneg (α := ℝ) k)
  apply bound.trans
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith [show (0:ℝ) ≤ k by exact_mod_cast Nat.zero_le k]

/-- Exact rational ordinary-moment caps on five dyadic product slabs. -/
theorem slab148 {z : Fin 148 → ℂ} (c : ℂ) (hz : ∑ j, z j = 0)
    (hc : ∑ j, ‖z j-c‖^(33/20:ℝ) ≤ 148) (k : ℕ) (hk : k ≤ 5)
    (hM : (2:ℝ)⁻¹^k ≤ ‖(rootPoly z).eval 0‖) :
    (∑ j, ‖z j‖^2)/148 ≤ 1+(k:ℝ)*(3/200) := by
  have h := dyadic_slab (by decide : 0 < 148) c hz hc k hk hM
  norm_num only [Nat.cast_ofNat] at h
  linarith [show 0 ≤ (k:ℝ) by exact_mod_cast Nat.zero_le k]

end Borcea.FiniteCells
