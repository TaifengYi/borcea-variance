import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A pointwise proof of the geometric median product majorant over the
subdisk needed for the degree-149 scalar cutoff. -/

namespace Borcea
open Real

private lemma exp_lower_for_small_radius {u : ℝ} (h : -(51/50 : ℝ) ≤ u) :
    (9/25 : ℝ) ≤ exp u := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mp
  have he : Real.log (9/25 : ℝ) = 2*Real.log 3 - 2*Real.log 5 := by
    rw [show (9/25:ℝ) = 3^2 / 5^2 by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow]; norm_num
  linarith [Real.log_three_lt_d9, Real.log_five_gt_d9]

private lemma exp_lower_for_positive_projection {u : ℝ} (h : -(13/10 : ℝ) ≤ u) :
    (4/15 : ℝ) ≤ exp u := by
  apply (Real.log_le_iff_le_exp (by norm_num)).mp
  have he : Real.log (4/15 : ℝ) = 2*Real.log 2 - (Real.log 3 + Real.log 5) := by
    rw [show (4/15:ℝ) = 2^2 / (3*5) by norm_num, Real.log_div (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; norm_num
  linarith [Real.log_two_lt_d9, Real.log_three_gt_d9, Real.log_five_gt_d9]

/-- A global squared-distance majorant for each site. The normalization is
`K=1+b²−2bv`. The linear exponent sums to zero under the two median moments. -/
theorem median_product_majorant {b v r x : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 6/25)
    (hv : |v| ≤ 1/100) (hr : 0 ≤ r) (hx : |x| ≤ 1) :
    let K := 1 + b^2 - 2*b*v
    let u := ((1-b*v)*(r-1) - b*(x-v))/K
    r^2 + b^2 - 2*b*r*x ≤ K * Real.exp (2*u) := by
  dsimp only
  let K := 1 + b^2 - 2*b*v
  let U := (1-b*v)*(r-1) - b*(x-v)
  let D := r^2 + b^2 - 2*b*r*x
  change D ≤ K * Real.exp (2*(U/K))
  obtain ⟨hvl,hvu⟩ := abs_le.mp hv
  obtain ⟨hxl,hxu⟩ := abs_le.mp hx
  have hvb : -(3/1250:ℝ) ≤ b*v ∧ b*v ≤ 3/1250 := by
    constructor <;> nlinarith [mul_nonneg hb (sub_nonneg.mpr hvu),
      mul_nonneg hb (sub_nonneg.mpr hvl)]
  have hK : (1244/1250 : ℝ) ≤ K := by dsimp [K]; nlinarith [sq_nonneg b]
  have hKpos : 0 < K := by linarith
  have hb2 : b^2 ≤ (6/25 : ℝ)^2 := pow_le_pow_left₀ hb hb' 2
  by_cases hsmall : r ≤ 1/9
  · have hlin : 0 ≤ (1-b*v)*r := mul_nonneg (by linarith [hvb.2]) hr
    have hpow : Real.exp (2*(U/K)) = Real.exp (U/K)^2 := by rw [two_mul, Real.exp_add]; ring
    rw [hpow]
    by_cases hxneg : x ≤ 0
    · have hu : -(51/50 : ℝ) ≤ U/K := by
        rw [le_div_iff₀ hKpos]; dsimp [U]; nlinarith [hvb.1, mul_nonpos_of_nonneg_of_nonpos hb hxneg]
      have hmul : D ≤ (r+b)^2 := by
        dsimp [D]; nlinarith [mul_nonneg (mul_nonneg hb hr) (sub_nonneg.mpr hxl)]
      have ht := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (exp_lower_for_small_radius hu) 2) hKpos.le
      nlinarith [pow_le_pow_left₀ (by positivity : 0 ≤ r+b)
        (add_le_add hsmall hb') 2]
    · have hu : -(13/10 : ℝ) ≤ U/K := by
        rw [le_div_iff₀ hKpos]; dsimp [U]; nlinarith [hvb.1, mul_nonneg hb (sub_nonneg.mpr hxu)]
      have ht := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by norm_num) (exp_lower_for_positive_projection hu) 2) hKpos.le
      dsimp [D]
      nlinarith [pow_le_pow_left₀ hr hsmall 2, mul_nonneg (mul_nonneg hb hr) (le_of_not_ge hxneg)]
  · have hrpos : 0 < r := by linarith
    by_cases hd : D ≤ 0
    · exact hd.trans (mul_nonneg hKpos.le (Real.exp_pos _).le)
    have hdpos : 0 < D := lt_of_not_ge hd
    let s := Real.sqrt r
    have hspos : 0 < s := Real.sqrt_pos.mpr hrpos
    have hs2 : s^2 = r := Real.sq_sqrt hr
    have hs : 1 ≤ 3*s := by
      by_contra! h
      have hsq := mul_pos (sub_pos.mpr h) (by positivity : 0 < 1 + 3*s)
      nlinarith
    have hc : b^2*(s+1)^2 ≤ K*r := by
      have h₁ := pow_le_pow_left₀ (by positivity : 0 ≤ s+1) (by linarith : s+1 ≤ 4*s) 2
      have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg b)
      have h₃ := mul_nonneg (show 0 ≤ K - 16*b^2 by nlinarith) hr
      rw [show (4*s)^2 = 16*r by nlinarith] at h₂
      nlinarith
    have hlog := Real.log_le_sub_one_of_pos hspos
    have hlogs : Real.log r = 2 * Real.log s := by rw [← hs2, Real.log_pow]; norm_num
    have hrem : b^2*(r-1)^2 ≤ K*r*(r-1-Real.log r) := by
      have h₁ := mul_le_mul_of_nonneg_right hc (sq_nonneg (s-1))
      have h₂ := mul_nonneg (mul_nonneg hKpos.le hr)
        (show 0 ≤ r-1-Real.log r-(s-1)^2 by nlinarith)
      have hid : (r-1)^2 = (s+1)^2*(s-1)^2 := by rw [← hs2]; ring
      rw [hid]
      nlinarith only [h₁,h₂]
    have htan := Real.log_le_sub_one_of_pos (div_pos hdpos (mul_pos hrpos hKpos))
    rw [Real.log_div hdpos.ne' (mul_pos hrpos hKpos).ne',
      Real.log_mul hrpos.ne' hKpos.ne'] at htan
    apply (div_le_iff₀' hKpos).mp
    apply (Real.log_le_iff_le_exp (div_pos hdpos hKpos)).mp
    rw [Real.log_div hdpos.ne' hKpos.ne']
    field_simp [hKpos.ne', hrpos.ne'] at htan ⊢
    apply (mul_le_mul_iff_left₀ hrpos).mp
    dsimp [D,U,K] at htan hrem ⊢
    nlinarith

end Borcea
