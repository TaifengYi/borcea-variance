import Borcea.EndpointSectorForms

namespace Borcea.EndpointGaussian
open EndpointSectorPolynomial
open scoped ComplexConjugate

def Nonnegative (e : Expr) : Prop :=
  ∀ t x y : ℝ, 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ e.eval t x y

private theorem denominator_ne_zero {z : ℂ} (hz : -|z.im|/3 ≤ z.re) : z+4 ≠ 0 := by
  intro he
  have h : z = -4 := by linear_combination he
  norm_num [h] at hz

private theorem weighted_lower {z : ℂ} (hl :
    4950^2*(‖z+4‖^2)^12 ≤ ‖(5+(3-4*Complex.I)*z)*numerator z‖^2) :
    4950*‖z+4‖^12 ≤ 5*(1+‖z‖)*‖numerator z‖ := by
  have hlin : 4950*‖z+4‖^12 ≤ ‖(5+(3-4*Complex.I)*z)*numerator z‖ := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
    calc
      _ = 4950^2*(‖z+4‖^2)^12 := by ring
      _ ≤ _ := hl
  rw [norm_mul] at hlin
  apply hlin.trans (mul_le_mul_of_nonneg_right _ (norm_nonneg _))
  have h := norm_add_le (5:ℂ) ((3-4*Complex.I)*z)
  have h5 : ‖(3:ℂ)-4*Complex.I‖ = 5 := by
    have hs : ‖(3:ℂ)-4*Complex.I‖^2=25 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    nlinarith [norm_nonneg ((3:ℂ)-4*Complex.I)]
  rw [Complex.norm_ofNat,norm_mul,h5] at h
  linarith

private theorem upper_bounds {z : ℂ} (hl : Nonnegative lowerForm) (hu : Nonnegative upperForm)
    (he : Nonnegative errorForm) (hz : -z.im/3 ≤ z.re) (hi : 0 ≤ z.im) :
    4950*‖z+4‖^12 ≤ 5*(1+‖z‖)*‖numerator z‖ ∧
    ‖numerator z‖ ≤ 2000*‖z+4‖^12 ∧ ‖remainder z‖ ≤ 9*‖z+4‖^13 := by
  obtain ⟨low,up,err⟩ := upper_wedge_polynomials hl hu he hi hz
  refine ⟨weighted_lower low,?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    exact up.trans_eq (by ring)
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    exact err.trans_eq (by ring)

/-- The certified polynomial inequalities bound both the approximant and
the residual in the half-Gaussian differential equation. -/
theorem approx_bounds (hl : Nonnegative lowerForm) (hu : Nonnegative upperForm)
    (he : Nonnegative errorForm) (z : ℂ) (hz : -|z.im|/3 ≤ z.re) :
    HasDerivAt approx (slope z) z ∧ ‖1+slope z-z*approx z‖ ≤ 9/1000 ∧
    99/100 ≤ (1+‖z‖)*‖approx z‖ ∧ ‖approx z‖ ≤ 2 := by
  have hne := denominator_ne_zero hz
  have hdn : 0 < ‖z+4‖ := norm_pos_iff.mpr hne
  obtain ⟨low,up,err⟩ : 4950*‖z+4‖^12 ≤ 5*(1+‖z‖)*‖numerator z‖ ∧
      ‖numerator z‖ ≤ 2000*‖z+4‖^12 ∧ ‖remainder z‖ ≤ 9*‖z+4‖^13 := by
    by_cases hi : 0 ≤ z.im
    · rw [abs_of_nonneg hi] at hz; exact upper_bounds hl hu he hz hi
    · have hn := le_of_not_ge hi
      rw [abs_of_nonpos hn] at hz
      have h1 : numerator (conj z) = conj (numerator z) := by simp [numerator,map_ofNat]
      have h2 : remainder (conj z) = conj (remainder z) := by simp [remainder,map_ofNat]
      have h3 : conj z+4 = conj (z+4) := by simp [map_ofNat]
      simpa only [h1,h2,h3,Complex.norm_conj] using upper_bounds hl hu he
        (z := conj z) (by simpa using hz) (by simpa using hn)
  have hc : 1+slope z-z*approx z = remainder z/(1000*(z+4)^13) := by dsimp [slope]; ring
  have hN : ‖approx z‖ = ‖numerator z‖/(1000*‖z+4‖^12) := by
    simp [approx,norm_div,norm_mul,norm_pow]
  refine ⟨hasDerivAt_approx hne,?_,?_,?_⟩
  · rw [hc,norm_div,norm_mul,norm_pow,Complex.norm_ofNat,div_le_iff₀ (by positivity)]
    linarith
  · rw [hN,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  · rw [hN,div_le_iff₀ (by positivity)]
    linarith

end Borcea.EndpointGaussian
