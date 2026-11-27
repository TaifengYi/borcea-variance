import Borcea.EndpointExteriorBeta
import Mathlib.Data.Nat.Choose.Bounds

namespace Borcea

private theorem scaled_beta_term {H p l j : ℕ} (hl : l≤H) (hj : j≤p) {u : ℂ}
    (hu : (p:ℝ)*‖u‖≤((H:ℝ)+2)*(1+(p:ℝ)⁻¹)) :
    ‖(betaRadialCoeff H p l j:ℂ)*(-u)^j‖ ≤ 3*((p:ℝ)+1)^l := by
  have hcoef : (p.choose j:ℝ)*((l+1).ascFactorial j:ℝ) ≤
      (p:ℝ)^j*((p:ℝ)+1)^l := by
    have he : p.choose j*(l+1).ascFactorial j = p.descFactorial j*(j+l).choose l := by
      rw [Nat.ascFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose,
        Nat.add_comm l j, Nat.choose_symm_add (a:=j) (b:=l)]
      ring
    have hb := Nat.mul_le_mul (p.descFactorial_le_pow j) ((Nat.choose_add_le_add_one_pow j l).trans
      (Nat.pow_le_pow_left (by omega : j+1≤p+1) l))
    exact_mod_cast he.trans_le hb
  have hpos : 0 ≤ (p:ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hp3 : (1+(p:ℝ)⁻¹)^j ≤ 3 :=
    (pow_le_pow_right₀ (by linarith : (1:ℝ)≤1+(p:ℝ)⁻¹) hj).trans
      (Real.one_add_inv_pow_le_exp.trans Real.exp_one_lt_three.le)
  have hD : 0 < ((H+2).ascFactorial j:ℝ) := by exact_mod_cast Nat.ascFactorial_pos H.succ j
  have hDj : ((H:ℝ)+2)^j ≤ ((H+2).ascFactorial j:ℝ) := by
    exact_mod_cast Nat.pow_succ_le_ascFactorial (H+2) j
  have hpow : ((p:ℝ)*‖u‖)^j ≤ 3*((H+2).ascFactorial j:ℝ) := by
    apply (pow_le_pow_left₀ (by positivity) hu j).trans
    rw [mul_pow,mul_comm (3:ℝ)]
    exact mul_le_mul hDj hp3 (by positivity) hD.le
  rw [betaRadialCoeff_rising _ _ _ _ hl,norm_mul,norm_pow,norm_neg]
  push_cast; simp only [norm_div,norm_mul,Complex.norm_natCast]
  rw [div_mul_eq_mul_div,div_le_iff₀ hD]
  calc
    _ ≤ ((p:ℝ)^j*((p:ℝ)+1)^l)*‖u‖^j :=
      mul_le_mul_of_nonneg_right hcoef (pow_nonneg (norm_nonneg _) _)
    _ = ((p:ℝ)*‖u‖)^j*((p:ℝ)+1)^l := by rw [mul_pow]; ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hpow (show 0≤((p:ℝ)+1)^l by positivity)]

private theorem scaled_beta_row {H p l : ℕ} (hl : l≤H) {u : ℂ}
    (hu : (p:ℝ)*‖u‖≤((H:ℝ)+2)*(1+(p:ℝ)⁻¹)) :
    ‖endpointBetaRow H p l u‖ ≤ 3*((p:ℝ)+1)*((p:ℝ)+1)^l := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range (p+1), 3*((p:ℝ)+1)^l := by
      apply Finset.sum_le_sum
      intro j hj; exact scaled_beta_term hl (by simpa using hj) hu
    _ = _ := by simp; ring
/-- A cutoff-independent tail bound. Scaling each beta coefficient by the collision count bounds the
small-factor tail with a linear prefactor. -/
theorem endpointBeta_scaled_tail {H p : ℕ} (b : Fin H → ℂ) {u : ℂ}
    (hu : (p:ℝ)*‖u‖≤((H:ℝ)+2)*(1+(p:ℝ)⁻¹)) {x : ℝ}
    (hb : (∑ j, ‖b j‖)/(H:ℝ)*((p:ℝ)+1) ≤ x) (hx : x ≤ 1/2) :
    ‖∑ j ∈ Finset.range H, betaSymmetric b (j+1)/(H.choose (j+1):ℂ)*endpointBetaRow H p (j+1) u‖ ≤
      2*x*(3*((p:ℝ)+1)) := by
  let y := (∑ j, ‖b j‖)/(H:ℝ)
  let D := 3*((p:ℝ)+1)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hx0 : 0 ≤ x := (show 0 ≤ y*((p:ℝ)+1) by positivity).trans hb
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
      rw [norm_mul]; apply (mul_le_mul hsym (scaled_beta_row (p:=p) hjH hu) (norm_nonneg _) (pow_nonneg hy _)).trans
      change y^(j+1)*(D*((p:ℝ)+1)^(j+1)) ≤ _
      rw [show y^(j+1)*(D*((p:ℝ)+1)^(j+1)) = D*(y*((p:ℝ)+1))^(j+1) by rw [mul_pow]; ring]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) hD
    _ ≤ _ := by rw [← Finset.mul_sum]; linarith only [mul_le_mul_of_nonneg_left (hgeom H) hD]

end Borcea
