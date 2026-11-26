import Borcea.EndpointReduction

/-! Scalar packets in `small_median.tex`, `small_median_all_degrees.tex`,
and the inherited degree-650 bridge. -/

namespace Borcea

private theorem quadratic_envelope_exp {n : ℕ} (hn : 149 ≤ n) (b : ℝ) :
    (((n:ℝ)^2 + (((n:ℝ)-1)^2-1)*b^2)/((n:ℝ)-1)^2)^(n-1) ≤
    Real.exp (2 + 1/((n:ℝ)-1) + ((n:ℝ)-1)*b^2) := by
  let m : ℝ := (n:ℝ)-1
  have hn' : (149:ℝ) ≤ n := by exact_mod_cast hn
  have hmp : 0 < m := by dsimp [m]; linarith
  have hcast : ((n-1 : ℕ):ℝ) = m := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have hnid : (n:ℝ) = m+1 := by dsimp [m]; ring
  have hpos : 0 ≤ ((n:ℝ)^2+(m^2-1)*b^2)/m^2 := by
    apply div_nonneg _ (sq_nonneg _)
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by dsimp [m]; nlinarith [sq_nonneg ((n:ℝ)-2)]) (sq_nonneg _))
  have hle : ((n:ℝ)^2+(m^2-1)*b^2)/m^2 ≤ 1+(2/m+(1/m)^2+b^2) := by
    rw [hnid,div_le_iff₀ (sq_pos_of_pos hmp)]
    field_simp
    nlinarith [sq_nonneg b]
  have he : 1+(2/m+(1/m)^2+b^2) ≤ Real.exp (2/m+(1/m)^2+b^2) := by
    linarith [Real.add_one_le_exp (2/m+(1/m)^2+b^2)]
  have h := pow_le_pow_left₀ hpos (hle.trans he) (n-1)
  rw [← Real.exp_nat_mul,hcast] at h
  have heq : m*(2/m+(1/m)^2+b^2) = 2+1/m+m*b^2 := by field_simp
  rwa [heq] at h

/-- An all-angle small-mark packet certified by a single scalar exponential
test, applicable in every degree from 149. -/
theorem markedBound_of_inherited_small {n : ℕ} (hn : 149 ≤ n) {b L : ℝ}
    (hb : b ≤ 6/25) (hL : 2+1/((n:ℝ)-1)+((n:ℝ)-1)*b^2 ≤ 2*L)
    (hnum : Real.exp L ≤ n) (z : Fin n → ℂ) (i : Fin n) (c : ℂ)
    (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d)
    (hnear : dist (z i) c ≤ b*((∑ j, dist (z j) c)/(n:ℝ)))
    {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i := by
  apply markedBound_of_scalar_quadratic hn hb _ z i c hm hnear hp
  apply (quadratic_envelope_exp hn b).trans ((Real.exp_le_exp.mpr hL).trans ?_)
  rw [two_mul,Real.exp_add,← sq]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hnum 2

/-- Both finite degree ranges of the inherited one-tenth and one-twentieth
median-disk arguments, with every normalized angle and no critical coordinates. -/
theorem inherited_small_disks {n : ℕ} (hn : 149 ≤ n) (hmax : n ≤ 5000)
    (z : Fin n → ℂ) (i : Fin n) (c : ℂ)
    (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d)
    (hnear : dist (z i) c ≤ (if n ≤ 1000 then 1/10 else 1/20)*
      ((∑ j, dist (z j) c)/(n:ℝ))) {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i := by
  have hn' : (149:ℝ) ≤ n := by exact_mod_cast hn
  have hfrac : 1/((n:ℝ)-1) ≤ 1/100 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hexp (k : ℕ) : Real.exp (k:ℝ) ≤ (11/4:ℝ)^k := by
    rw [← mul_one (k:ℝ), Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _
  by_cases hsmall : n ≤ 1000
  · simp [hsmall] at hnear
    by_cases hhalf : n ≤ 500
    · have hhi : (n:ℝ) ≤ 500 := by exact_mod_cast hhalf
      apply markedBound_of_inherited_small hn (L:=4) (by norm_num) (by linarith) _ z i c hm hnear hp
      exact (hexp 4).trans (by norm_num; linarith)
    · have hhi : (n:ℝ) ≤ 1000 := by exact_mod_cast hsmall
      have hlo : (500:ℝ) ≤ n := by exact_mod_cast (show 500 ≤ n by omega)
      apply markedBound_of_inherited_small hn (L:=6) (by norm_num) (by linarith) _ z i c hm hnear hp
      exact (hexp 6).trans (by norm_num; linarith)
  · simp [hsmall] at hnear
    by_cases hhalf : n ≤ 3500
    · have hhi : (n:ℝ) ≤ 3500 := by exact_mod_cast hhalf
      have hlo : (1000:ℝ) ≤ n := by exact_mod_cast (show 1000 ≤ n by omega)
      apply markedBound_of_inherited_small hn (L:=6) (by norm_num) (by linarith) _ z i c hm hnear hp
      exact (hexp 6).trans (by norm_num; linarith)
    · have hhi : (n:ℝ) ≤ 5000 := by exact_mod_cast hmax
      have hlo : (3500:ℝ) ≤ n := by exact_mod_cast (show 3500 ≤ n by omega)
      apply markedBound_of_inherited_small hn (L:=8) (by norm_num) (by linarith) _ z i c hm hnear hp
      exact (hexp 8).trans (by norm_num; linarith)

/-- The scalar join for both of the original 180–189 and 190–199 bridges. -/
theorem degrees180_199_scalar_markedBound {n : ℕ} (hn : 180 ≤ n) (hN : n ≤ 199)
    (z : Fin n → ℂ) (i : Fin n) (c : ℂ)
    (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d)
    (hnear : dist (z i) c ≤ (196/1000)*((∑ j, dist (z j) c)/(n:ℝ)))
    {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i := by
  apply markedBound_of_scalar_quadratic (by omega) (by norm_num) _ z i c hm hnear hp
  interval_cases n <;> norm_num

end Borcea
