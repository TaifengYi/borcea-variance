import Borcea.EndpointExteriorBeta

namespace Borcea

private theorem beta_row_scaled {H p l : ℕ} (hl : l ≤ H) {u : ℂ}
    (hu : ‖u‖ ≤ ((H:ℝ)+2)) :
    ‖endpointBetaRow H p l u‖ ≤ ∑ j ∈ Finset.range (p+1),
      (p.choose j:ℝ)*((l+1).ascFactorial j:ℝ) := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro j hj
  have hd : ((H:ℝ)+2)^j ≤ ((H+2).ascFactorial j:ℝ) := by
    exact_mod_cast Nat.pow_succ_le_ascFactorial (H+2) j
  have hratio : ‖u‖^j ≤ ((H+2).ascFactorial j:ℝ) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hu j).trans
    exact hd
  rw [betaRadialCoeff_rising _ _ _ _ hl,norm_mul,norm_pow,norm_neg]
  push_cast
  simp only [norm_div,norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_left hratio (by positivity)).trans
  have ha : (0:ℝ) < ((H+2).ascFactorial j:ℝ) := by
    exact_mod_cast Nat.ascFactorial_pos H.succ j
  exact le_of_eq (by field_simp)


private theorem endpointBeta_row_bound {H p l : ℕ} (hl : l ≤ H) {u : ℂ}
    (hu : ‖u‖ ≤ ((H:ℝ)+2)) :
    ‖endpointBetaRow H p l u‖ ≤
      (∑ j ∈ Finset.range (p+1), (p.choose j:ℝ)*(j.factorial:ℝ))*(2^p:ℝ)^l := by
  have bound := beta_row_scaled (p:=p) hl hu
  apply bound.trans
  rw [Finset.sum_mul]; apply Finset.sum_le_sum
  intro j hj
  have hjp : j ≤ p := by simpa using hj
  have pow2 (k : ℕ) : k+1 ≤ 2^k := by induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have ha : ((l+1).ascFactorial j:ℝ) ≤ (j.factorial:ℝ)*(2^p:ℝ)^l := by
    exact_mod_cast (Nat.ascFactorial_le_factorial_mul_pow (l+1) j).trans
      (Nat.mul_le_mul_left _ (by
        rw [← Nat.pow_mul,Nat.mul_comm p l,Nat.pow_mul]
        exact (Nat.pow_le_pow_left (pow2 l) j).trans (Nat.pow_le_pow_right (by positivity) hjp)))
  calc
    _ ≤ (p.choose j:ℝ)*((j.factorial:ℝ)*(2^p:ℝ)^l) := by gcongr
    _ = _ := by ring

/-- A cutoff-independent tail bound. The quantity x includes the factor
`2^p` from bounding the small elementary symmetric means. -/
theorem endpointBeta_tail_bound {H p : ℕ} (b : Fin H → ℂ) {u : ℂ}
    (hu : ‖u‖ ≤ (H:ℝ)+2) {x : ℝ}
    (hb : (∑ j, ‖b j‖)/(H:ℝ)*(2:ℝ)^p ≤ x) (hx : x ≤ 1/2) :
    ‖∑ j ∈ Finset.range H, betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H p (j+1) u‖ ≤
      2*x*(∑ j ∈ Finset.range (p+1), (p.choose j:ℝ)*(j.factorial:ℝ)) := by
  let y := (∑ j, ‖b j‖)/(H:ℝ)
  let D := ∑ j ∈ Finset.range (p+1), (p.choose j:ℝ)*(j.factorial:ℝ)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hx0 : 0 ≤ x := (show 0 ≤ y*(2:ℝ)^p by positivity).trans hb
  have hgeom (k : ℕ) : ∑ j ∈ Finset.range k,x^(j+1) ≤ 2*x := by
    induction k with
    | zero => simp; positivity
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ x (_+1),← Finset.sum_mul,Nat.zero_add,pow_one]
      nlinarith only [mul_le_mul_of_nonneg_right ih hx0,mul_le_mul_of_nonneg_right hx hx0]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range H, D*x^(j+1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjH : j+1 ≤ H := by simpa using hj
      have hsym : ‖betaSymmetric b (j+1)/(H.choose (j+1):ℂ)‖ ≤ y^(j+1) := by
        rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hjH),mul_comm]
        exact beta_coefficient_abs b (j+1)
      rw [norm_mul]; apply (mul_le_mul hsym (endpointBeta_row_bound (p:=p) hjH hu) (norm_nonneg _) (pow_nonneg hy _)).trans
      change y^(j+1)*(D*((2:ℝ)^p)^(j+1)) ≤ _
      rw [show y^(j+1)*(D*((2:ℝ)^p)^(j+1)) = D*(y*(2:ℝ)^p)^(j+1) by rw [mul_pow]; ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) hD
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [mul_le_mul_of_nonneg_left (hgeom H) hD]

end Borcea
