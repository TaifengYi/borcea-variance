import Borcea.EndpointReduction

namespace Borcea

/-- The squared scalar envelope is strictly below the squared degree whenever
the squared radius in the natural degree scale is at most `2 (log n - 1)`. -/
theorem scalar_envelope_lt_degree_sq {n : ℕ} (hn : 2 ≤ n) {b : ℝ}
    (hcut : ((n:ℝ)-1)*b^2 ≤ 2*(Real.log n-1)) :
    (((n:ℝ)^2+(((n:ℝ)-1)^2-1)*b^2)/((n:ℝ)-1)^2)^(n-1) < (n:ℝ)^2 := by
  let m : ℝ := (n:ℝ)-1
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have mp : 0 < m := by dsimp [m]; linarith
  have m₁ : 1 ≤ m := by dsimp [m]; linarith
  have mc : ((n-1:ℕ):ℝ) = m := by simp [m,Nat.cast_sub (show 1≤n by omega)]
  have n_eq : (n:ℝ) = m+1 := by dsimp [m]; ring
  have hbase : 0 ≤ ((n:ℝ)^2+(m^2-1)*b^2)/m^2 := by
    exact div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg (by nlinarith [sq_nonneg (m-1)])
      (sq_nonneg _))) (sq_nonneg _)
  have hmajor : ((n:ℝ)^2+(m^2-1)*b^2)/m^2 ≤ (1+1/m)^2*(1+b^2) := by
    rw [div_le_iff₀ (sq_pos_of_pos mp),n_eq]
    have hh : (1+1/m)^2*(1+b^2)*m^2=(m+1)^2*(1+b^2) := by field_simp
    rw [hh]
    nlinarith [mul_nonneg mp.le (sq_nonneg b),sq_nonneg b]
  have h₁ : (1+1/m)^2 < (Real.exp (1/m))^2 := by
    apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    linarith [Real.add_one_lt_exp (show 1/m ≠ 0 by positivity)]
  have h₂ : 1+b^2 ≤ Real.exp (b^2) := by linarith [Real.add_one_le_exp (b^2)]
  have hstep := hmajor.trans_lt (mul_lt_mul_of_lt_of_le_of_pos_of_nonneg h₁ h₂
    (by positivity) (sq_nonneg _))
  change (((n:ℝ)^2+(m^2-1)*b^2)/m^2)^(n-1) < _
  apply (pow_lt_pow_left₀ hstep hbase (show n-1 ≠ 0 by omega)).trans_le
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul,mc]
  have hcancel : m*(2*(1/m)+b^2) = 2+m*b^2 := by field_simp
  calc
    _ = Real.exp (2+m*b^2) := by exact congrArg Real.exp hcancel
    _ ≤ Real.exp (2*Real.log n) := Real.exp_le_exp.mpr (by change m*b^2 ≤ _ at hcut; linarith)
    _ = _ := by rw [two_mul,Real.exp_add,Real.exp_log (by linarith),sq]

private lemma scalar_radius_le {n : ℕ} (hn : 180 ≤ n) {b : ℝ}
    (hcut : ((n:ℝ)-1)*b^2 ≤ 2*(Real.log n-1)) : b ≤ 6/25 := by
  have hn' : (180:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have hlog : Real.log 180 ≤ 6 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).mpr
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.7)
      (show 2.7 ≤ Real.exp 1 by linarith [Real.exp_one_gt_d9]) 6
    rw [← Real.exp_nat_mul] at h
    norm_num at h ⊢; linarith
  have hratio := Real.log_le_sub_one_of_pos (div_pos hnpos (by norm_num : (0:ℝ) < 180))
  rw [Real.log_div hnpos.ne' (by norm_num)] at hratio
  by_contra! h
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6/25) h.le 2) (by linarith : (0:ℝ) ≤ n-1)
  linarith

/-- All angles on the inner disk in the original coordinates. -/
theorem large_degree_inner_markedBound {n : ℕ} (hn : 180 ≤ n) {b : ℝ}
    (hcut : ((n:ℝ)-1)*b^2 ≤ 2*(Real.log n-1)) (z : Fin n → ℂ) (i : Fin n) (c : ℂ)
    (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d)
    (hnear : dist (z i) c ≤ b * ((∑ j, dist (z j) c)/n))
    {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i :=
  markedBound_of_scalar_quadratic (by omega) (scalar_radius_le hn hcut)
    (scalar_envelope_lt_degree_sq (by omega) hcut).le z i c hm hnear hp

private theorem log_cut_eighth {n : ℕ} (hn : 180 ≤ n) (hN : n ≤ 650) :
    ((n:ℝ)-1)*(1/8:ℝ)^2 ≤ 2*(Real.log n-1) := by
  have hn' : (180:ℝ) ≤ n := by exact_mod_cast hn
  have hN' : (n:ℝ) ≤ 650 := by exact_mod_cast hN
  have hnp : (0:ℝ) < n := by linarith
  by_cases hb : (n:ℝ) ≤ 513
  · have h₅ : 5 ≤ Real.log n := (Real.le_log_iff_exp_le hnp).mpr
      (exp_five_lt_149.le.trans (by linarith))
    linarith
  · have h₆ : 49/8 ≤ Real.log n := by
      apply (Real.le_log_iff_exp_le hnp).mpr
      have ht : (Real.exp (49/8))^8 ≤ (Real.exp 1)^49 := by
        rw [← Real.exp_nat_mul,← Real.exp_nat_mul]; norm_num
      have hh := ht.trans (pow_le_pow_left₀ (Real.exp_nonneg _) Real.exp_one_lt_d9.le 49)
      by_contra! h
      have hh' := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 513)
        ((le_of_not_ge hb).trans h.le) 8
      norm_num at hh hh' ⊢
      linarith
    linarith

/-- The complete degree-300 manuscript scalar subcase through radius 1/8,
with the same conclusion down to degree 180. -/
theorem large_degree_eighth_markedBound {n : ℕ} (hn : 180 ≤ n) (hN : n ≤ 650)
    (z : Fin n → ℂ) (i : Fin n) (c : ℂ)
    (hm : ∀ d : ℂ, (∑ j, dist (z j) c) ≤ ∑ j, dist (z j) d)
    (hnear : dist (z i) c ≤ (1/8) * ((∑ j, dist (z j) c)/n))
    {p : ℝ} (hp : 1 ≤ p) : MarkedBound p z i :=
  large_degree_inner_markedBound hn (log_cut_eighth hn hN) z i c hm hnear hp

/-- The radial cutoff also bounds the reciprocal mass at *every* radius.
The maximum modulus argument controls the scaled product outside the disk. -/
theorem EndpointViolation.mass_gt_log_cut {n : ℕ} (hn : 180 ≤ n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (v : EndpointViolation z i a) :
    2*(Real.log n-1) < a^2 * ((rootPoly z).derivative.roots.map
      (fun ξ => ((dist (z i) ξ)^2)⁻¹)).sum := by
  let m : ℝ := (n:ℝ)-1
  let K := 2*(Real.log n-1)
  let A := Real.sqrt (K/m)
  have hn' : (180:ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0:ℝ) < n := by linarith
  have mp : 0 < m := by dsimp [m]; linarith
  have h₅ : 5 ≤ Real.log n := (Real.le_log_iff_exp_le hnpos).mpr
    (exp_five_lt_149.le.trans (by linarith))
  have hK : 0 < K := by dsimp [K]; linarith
  have hA : 0 < A := Real.sqrt_pos.mpr (div_pos hK mp)
  have hs : m*A^2 = K := by
    rw [show A^2=K/m from Real.sq_sqrt (div_pos hK mp).le,mul_comm,div_mul_cancel₀ _ mp.ne']
  have hmax := scalar_radius_le hn hs.le
  have hAa : A < a := by
    by_contra! hsmall
    have hM := large_degree_inner_markedBound hn hs.le z i 0
      (by simpa only [dist_zero_right] using v.median)
      (by simpa only [v.mark_eq,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg v.radius_pos.le,
          v.total,div_self hnpos.ne',mul_one] using hsmall) (p:=1) le_rfl
    obtain ⟨w,hw,hd⟩ := hM 0
    simp only [Real.rpow_one,dist_zero_right,v.total,div_self hnpos.ne'] at hd
    exact (v.outside _ hw).not_ge hd
  let H := (((n:ℝ)^2+(m^2-1)*A^2)/m^2)^(n-1)
  have hH : H < (n:ℝ)^2 := scalar_envelope_lt_degree_sq (by omega) hs.le
  have hsqrt : Real.sqrt H < n := (Real.sqrt_lt' hnpos).mpr hH
  have hrad := scalar_product_radial_of_boundary z i hA (by linarith) hAa.le
    (le_max_left 1 (Real.sqrt H)) (fun y hy hmed => by
      have he := largeDegree_scalar_quadratic (by omega : 149 ≤ n) y i hA.le hmax hy hmed
      change _^2 ≤ H at he
      exact (Real.le_sqrt_of_sq_le he).trans (le_max_right _ _)) v.mark_eq v.total v.median
  rw [← show m*A^2=2*(Real.log n-1) from hs]
  exact critical_mass_of_scaled_product (by omega) z i v.radius_pos hA.le v.simple
    (hrad.trans_lt (max_lt (by linarith) hsqrt))

end Borcea
