import Borcea.MedianCoercivity

namespace Borcea

/-- Moving the evaluation point a short distance from the median preserves
exponential product decay when the ordinary radii have positive deviation. -/
theorem endpoint_shifted_product {n : ℕ} (hn : 0 < n) (z : Fin n → ℂ)
    (ht : ∑ j, ‖z j‖ = n) {ε ω : ℝ} (hε : 0 ≤ ε) (he1 : ε ≤ 1) (hω : 0 ≤ ω)
    (hdev : ω ≤ (∑ j, |‖z j‖-1|)/(n:ℝ)) (hεω : 32*ε ≤ ω^2)
    (hnω : 32 ≤ (n:ℝ)*ω^2) : ∏ j, ‖(ε:ℂ)-z j‖ ≤ 1/2 := by
  let d := 1+ε
  let r (j : Fin n) := (‖z j‖+ε)/d
  have hd : 0 < d := by dsimp [d]; linarith
  have hd1 : d ≤ 2 := by dsimp [d]; linarith
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have hsum : ∑ j, r j = n := by
    simp only [r,← Finset.sum_div,Finset.sum_add_distrib,ht,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]; rw [div_eq_iff hd.ne']; dsimp [d]; ring
  have hr (j) : 0 ≤ r j := div_nonneg (add_nonneg (norm_nonneg _) hε) hd.le
  let V := (∑ j, |r j-1|)/(n:ℝ)
  have hv0 : 0 ≤ V := by dsimp [V]; positivity
  have hΔ (j) : |r j-1| = |‖z j‖-1| / d := by
    have h : r j-1 = (‖z j‖-1)/d := by dsimp [r]; field_simp; dsimp [d]; ring
    rw [h,abs_div,abs_of_pos hd]
  have hV : ω ≤ d*V := by
    apply hdev.trans_eq
    dsimp only [V]; simp_rw [hΔ]
    rw [← Finset.sum_div]; field_simp
  have hv : ω^2 ≤ 4*V^2 := by
    have h := pow_le_pow_left₀ hω (hV.trans (mul_le_mul_of_nonneg_right hd1 hv0)) 2
    linarith only [h]
  have hb := radial_product_exponential hn r hr hsum
  change (∏ j,r j)^2 ≤ Real.exp (-(n:ℝ)*V^2/2) at hb
  have hp : (∏ j, ‖(ε:ℂ)-z j‖) ≤ d^n * ∏ j,r j := by
    calc
      _ ≤ ∏ j, (d*r j) := by
        apply Finset.prod_le_prod (fun j _ => norm_nonneg _)
        intro j _
        rw [show d*r j=‖z j‖+ε by dsimp [r]; field_simp]
        simpa only [Complex.norm_real,Real.norm_of_nonneg hε,add_comm] using norm_sub_le (ε:ℂ) (z j)
      _ = _ := by simp [Finset.prod_mul_distrib]
  have hdexp : d^n ≤ Real.exp ((n:ℝ)*ε) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hd.le (by dsimp [d]; linarith [Real.add_one_le_exp ε]) n
  have hsq := pow_le_pow_left₀ (Finset.prod_nonneg (fun j _ => norm_nonneg _)) hp 2
  rw [mul_pow] at hsq
  have h := hsq.trans (mul_le_mul (pow_le_pow_left₀ (pow_nonneg hd.le _) hdexp 2) hb
    (sq_nonneg _) (sq_nonneg _))
  rw [sq (Real.exp _),← Real.exp_add,← Real.exp_add] at h
  have harg : (n:ℝ)*ε + n*ε + -(n:ℝ)*V^2/2 ≤ -2 := by
    nlinarith only [hnω,mul_le_mul_of_nonneg_left hεω hnR.le,mul_le_mul_of_nonneg_left hv hnR.le]
  have hexp : Real.exp (-2) ≤ 1/4 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    have h := Real.quadratic_le_exp_of_nonneg (by norm_num : 0 ≤ (2:ℝ))
    norm_num at h ⊢
    linarith
  have hh := h.trans ((Real.exp_le_exp.mpr harg).trans hexp)
  nlinarith only [hh,Finset.prod_nonneg (s:=Finset.univ) (fun j _ => norm_nonneg ((ε:ℂ)-z j))]

end Borcea
