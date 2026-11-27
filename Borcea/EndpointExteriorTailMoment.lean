import Borcea.EndpointExteriorScaledTail

namespace Borcea

private noncomputable def betaMass (p j : ℕ) : ℝ :=
  (p.descFactorial j:ℝ)/(p:ℝ)^j

private theorem betaMass_le_one (p j : ℕ) : betaMass p j ≤ 1 := by
  by_cases hp : p=0
  · subst p; cases j <;> simp [betaMass]
  have hp' : 0<(p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  apply (div_le_one (pow_pos hp' j)).mpr
  exact_mod_cast p.descFactorial_le_pow j

private theorem betaMass_moment (p : ℕ) :
    ∑ j ∈ Finset.range (p+1), ((j:ℝ)+1)*betaMass p j ≤ 2*(p:ℝ)+1 := by
  have step (j : ℕ) (hj : j≤p) :
      (p:ℝ)*betaMass p (j+1) = ((p:ℝ)-j)*betaMass p j := by
    by_cases hp : p=0
    · subst p; simp [show j=0 by omega]
    have hp' : 0<(p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
    simp only [betaMass,Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hj,pow_succ]
    field_simp
  have tel (k : ℕ) (hk : k≤p+1) :
      ∑ j ∈ Finset.range k, (j:ℝ)*betaMass p j = (p:ℝ)*(1-betaMass p k) := by
    induction k with
    | zero => simp [betaMass]
    | succ k ih =>
      rw [Finset.sum_range_succ,ih (by omega)]
      linarith only [step k (by omega)]
  have w := tel (p+1) le_rfl
  have q : ∑ j ∈ Finset.range (p+1), betaMass p j ≤ (p:ℝ)+1 := by
    simpa using Finset.sum_le_sum (s:=Finset.range (p+1)) (fun j _ => betaMass_le_one p j)
  have hpq : 0 ≤ (p:ℝ)*betaMass p (p+1) := by dsimp [betaMass]; positivity
  simp_rw [add_mul,one_mul,Finset.sum_add_distrib]
  linarith only [q,w,hpq]

private theorem betaMass_term {H p l j : ℕ} (hl : l+1≤H) (hj : j≤p) {u : ℂ}
    (hu : (p:ℝ)*‖u‖≤((H:ℝ)+2)*(1+(p:ℝ)⁻¹)) :
    ‖(betaRadialCoeff H p (l+1) j:ℂ)*(-u)^j‖ ≤
      3*((p:ℝ)+1)^l*(((j:ℝ)+1)*betaMass p j) := by
  by_cases hp : p=0
  · subst p; obtain rfl : j=0 := by omega
    rw [betaRadialCoeff_rising _ _ _ _ hl]
    norm_num [betaMass]
  have hp' : 0<(p:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hp
  have he : p.choose j*((l+1)+1).ascFactorial j = p.descFactorial j*(j+(l+1)).choose (l+1) := by
    rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
      Nat.add_comm (l+1) j, Nat.choose_symm_add (a:=j) (b:=l+1)]
    ring
  have hb : (j+(l+1)).choose (l+1) ≤ (j+1)*(p+1)^l := by
    apply (Nat.choose_add_le_add_one_pow j (l+1)).trans
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have hcoef : (p.choose j:ℝ)*(((l+1)+1).ascFactorial j:ℝ) ≤
      (p.descFactorial j:ℝ)*(((j:ℝ)+1)*((p:ℝ)+1)^l) := by
    exact_mod_cast he.trans_le (Nat.mul_le_mul_left _ hb)
  have hi : 0≤(p:ℝ)⁻¹ := by positivity
  have h3 : (1+(p:ℝ)⁻¹)^j ≤ 3 :=
    (pow_le_pow_right₀ (by linarith : (1:ℝ)≤1+(p:ℝ)⁻¹) hj).trans
      (Real.one_add_inv_pow_le_exp.trans Real.exp_one_lt_three.le)
  have hD : 0 < ((H+2).ascFactorial j:ℝ) := by exact_mod_cast Nat.ascFactorial_pos H.succ j
  have hDj : ((H:ℝ)+2)^j ≤ ((H+2).ascFactorial j:ℝ) := by
    exact_mod_cast Nat.pow_succ_le_ascFactorial (H+2) j
  have hpow : ‖u‖^j ≤ 3*((H+2).ascFactorial j:ℝ)/(p:ℝ)^j := by
    rw [le_div_iff₀ (pow_pos hp' _),mul_comm,←mul_pow]
    apply (pow_le_pow_left₀ (by positivity) hu j).trans
    rw [mul_pow,mul_comm (3:ℝ)]
    exact mul_le_mul hDj h3 (by positivity) hD.le
  rw [betaRadialCoeff_rising _ _ _ _ hl,norm_mul,norm_pow,norm_neg]
  push_cast; simp only [norm_div,norm_mul,Complex.norm_natCast]
  rw [div_mul_eq_mul_div,div_le_iff₀ hD]
  apply (mul_le_mul hcoef hpow (by positivity) (by positivity)).trans
  dsimp [betaMass]
  exact le_of_eq (by ring)

private theorem betaMass_row {H p l : ℕ} (hl : l+1≤H) {u : ℂ}
    (hu : (p:ℝ)*‖u‖≤((H:ℝ)+2)*(1+(p:ℝ)⁻¹)) :
    ‖endpointBetaRow H p (l+1) u‖ ≤ 3*((p:ℝ)+1)^l*(2*p+1) := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (p+1), 3*((p:ℝ)+1)^l*(((j:ℝ)+1)*betaMass p j) := by
      apply Finset.sum_le_sum
      intro j hj; exact betaMass_term hl (by simpa using hj) hu
    _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (betaMass_moment p) (by positivity)

/-- A normalized row envelope sums the entire perturbation with a geometric series. -/
theorem endpointBeta_tail_of_rows {H p : ℕ} (b : Fin H → ℂ) {u : ℂ} {C : ℝ} (hC : 0≤C)
    (hrow : ∀ j, j+1≤H → ‖endpointBetaRow H p (j+1) u‖ ≤ C*((p:ℝ)+1)^j)
    (hx : (∑ j, ‖b j‖)/(H:ℝ)*((p:ℝ)+1) ≤ 1/2) :
    ‖∑ j ∈ Finset.range H, betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H p (j+1) u‖ ≤
      2*C*((∑ j, ‖b j‖)/(H:ℝ)) := by
  let y := (∑ j, ‖b j‖)/(H:ℝ)
  let x := y*((p:ℝ)+1)
  let D := C*y
  have hy : 0≤y := by dsimp [y]; positivity
  have hD : 0≤D := by dsimp [D]; positivity
  have hx' : x ≤ 1/2 := hx
  have hx0 : 0≤x := by dsimp [x]; positivity
  have hgeom (k : ℕ) : ∑ j ∈ Finset.range k,x^j ≤ 2 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ']
      simp only [pow_succ,← Finset.sum_mul,pow_zero]
      nlinarith only [mul_le_mul_of_nonneg_right ih hx0,hx']
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range H, D*x^j := by
      apply Finset.sum_le_sum
      intro j hj
      have hjH : j+1 ≤ H := by simpa using hj
      have hsym : ‖betaSymmetric b (j+1)/(H.choose (j+1):ℂ)‖ ≤ y^(j+1) := by
        rw [norm_div,Complex.norm_natCast,div_le_iff₀ (by exact_mod_cast Nat.choose_pos hjH),mul_comm]
        exact beta_coefficient_abs b (j+1)
      rw [norm_mul]
      apply (mul_le_mul hsym (hrow j hjH) (norm_nonneg _) (pow_nonneg hy _)).trans
      dsimp only [D,x]
      rw [pow_succ,mul_pow]
      exact le_of_eq (by ring)
    _ ≤ _ := by rw [← Finset.mul_sum]; have := mul_le_mul_of_nonneg_left (hgeom H) hD; dsimp [D,y] at this; linarith only [this]

/-- The first factorial moment cancels one count factor in the entire beta tail. -/
theorem endpointBeta_first_moment_tail {H p : ℕ} (b : Fin H → ℂ) {u : ℂ}
    (hu : (p:ℝ)*‖u‖≤((H:ℝ)+2)*(1+(p:ℝ)⁻¹))
    (hx : (∑ j, ‖b j‖)/(H:ℝ)*((p:ℝ)+1) ≤ 1/2) :
    ‖∑ j ∈ Finset.range H, betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H p (j+1) u‖ ≤
      6*((∑ j, ‖b j‖)/(H:ℝ))*(2*p+1) := by
  have hr (j : ℕ) (hj : j+1≤H) : ‖endpointBetaRow H p (j+1) u‖ ≤ (3*(2*p+1))*((p:ℝ)+1)^j := by
    apply (betaMass_row (p:=p) hj hu).trans
    exact le_of_eq (by ring)
  apply (endpointBeta_tail_of_rows b (by positivity) hr hx).trans
  exact le_of_eq (by ring)

end Borcea