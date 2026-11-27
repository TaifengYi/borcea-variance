import Borcea.EndpointExteriorClearance

namespace Borcea

private lemma strong_binomial_boundary {q δ : ℝ} (hq : 0≤q) (hd : 0≤δ) (hs : q+δ≤1)
    (j : ℕ) : ((j:ℝ)+1)*δ*q^(j+1) ≤ 3/8 := by
  have hqexp : q ≤ Real.exp (-δ) := by linarith only [hs,Real.add_one_le_exp (-δ)]
  have hqpow := pow_le_pow_left₀ hq hqexp (j+1)
  rw [← Real.exp_nat_mul] at hqpow
  let x := ((j:ℝ)+1)*δ
  have hx : 0≤x := by dsimp [x]; positivity
  have hq' : q^(j+1) ≤ Real.exp (-x) := by
    have he : -x = ((j+1:ℕ):ℝ)*(-δ) := by dsimp [x]; push_cast; ring
    rw [he]; exact hqpow
  have ht : x ≤ Real.exp (x-1) := by linarith only [Real.add_one_le_exp (x-1)]
  have h8 := Real.sum_le_exp_of_nonneg (x:=(1:ℝ)) (by norm_num) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at h8
  calc
    _ ≤ x*Real.exp (-x) := mul_le_mul_of_nonneg_left hq' hx
    _ ≤ Real.exp (x-1)*Real.exp (-x) := mul_le_mul_of_nonneg_right ht (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [←Real.exp_add]; congr 1 <;> ring
    _ ≤ _ := by rw [Real.exp_neg,inv_eq_one_div,div_le_iff₀ (Real.exp_pos _)]; linarith only [h8]

/-- The extra radial factor in a shifted coefficient allows half the unit-mass bound
for every positive shift. -/
theorem shifted_binomial_three_eighths {q δ : ℝ} (hq : 0≤q) (hd : 0≤δ) (hs : q+δ≤1)
    (j k : ℕ) : δ^(k+1)*q^(j+1)*((j+(k+1)).choose (k+1):ℝ) ≤ 3/8 := by
  have hq1 : q≤1 := by linarith
  have hd1 : δ≤1 := by linarith
  induction k generalizing j with
  | zero =>
    simp only [zero_add,pow_one,Nat.choose_one_right,Nat.cast_add,Nat.cast_one]
    linarith only [strong_binomial_boundary hq hd hs j]
  | succ k ih =>
    induction j with
    | zero =>
      simp only [zero_add,pow_one,Nat.choose_self,Nat.cast_one,mul_one]
      have hδ : δ^(k+1+1)≤δ := by
        simpa only [pow_one] using (pow_le_pow_of_le_one hd hd1 (show 1≤k+1+1 by omega))
      have hsq := mul_self_le_mul_self (add_nonneg hq hd) hs
      have hqd : 4*δ*q≤1 := by nlinarith only [sq_nonneg (q-δ),hsq]
      linarith only [hqd,mul_le_mul_of_nonneg_right hδ hq]
    | succ j prev =>
      have h1 := mul_le_mul_of_nonneg_left (ih (j+1)) hd
      have h2 := mul_le_mul_of_nonneg_left prev hq
      rw [show j+1+(k+1+1)=(j+(k+1+1))+1 by omega,Nat.choose_succ_succ,Nat.cast_add]
      rw [show j+1+(k+1)=j+(k+1+1) by omega] at h1
      simp only [pow_succ] at h1 h2 ⊢
      nlinarith only [h1,h2,hs]

end Borcea