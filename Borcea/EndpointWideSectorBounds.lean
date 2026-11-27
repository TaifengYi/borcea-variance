import Borcea.EndpointWideSectorForms

namespace Borcea.EndpointWideGaussian
open EndpointSectorPolynomial
open scoped ComplexConjugate

def Nonnegative (e : Expr) : Prop :=
  ∀ t x y : ℝ, 0 ≤ t → 0 ≤ x → 0 ≤ y → 0 ≤ e.eval t x y

private theorem denominator_ne_zero {z : ℂ} (hz : -(11/20)*|z.im| ≤ z.re) : z+5 ≠ 0 := by
  intro he
  have h : z = -5 := by linear_combination he
  norm_num [h] at hz

private theorem weighted_lower {z : ℂ} (hl :
    870000000^2*(‖z+5‖^2)^18 ≤ ‖(1+(-Complex.I)*z)*numerator z‖^2) :
    870000000*‖z+5‖^18 ≤ (1+‖z‖)*‖numerator z‖ := by
  have hlin : 870000000*‖z+5‖^18 ≤ ‖(1+(-Complex.I)*z)*numerator z‖ := by
    apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (norm_nonneg _)
    calc
      _ = 870000000^2*(‖z+5‖^2)^18 := by ring
      _ ≤ _ := hl
  rw [norm_mul] at hlin
  apply hlin.trans (mul_le_mul_of_nonneg_right _ (norm_nonneg _))
  simpa only [norm_one,norm_mul,norm_neg,Complex.norm_I,one_mul] using norm_add_le (1:ℂ) ((-Complex.I)*z)

private theorem upper_bounds {z : ℂ} (hl : Nonnegative lowerForm) (hu : Nonnegative upperForm)
    (he : Nonnegative errorForm) (hz : -(11/20)*z.im ≤ z.re) (hi : 0 ≤ z.im) :
    870000000*‖z+5‖^18 ≤ (1+‖z‖)*‖numerator z‖ ∧
    ‖numerator z‖ ≤ 2000000000*‖z+5‖^18 ∧ ‖remainder z‖ ≤ 1200000*‖z+5‖^19 := by
  obtain ⟨low,up,err⟩ := upper_wedge_polynomials hl hu he hi hz
  refine ⟨weighted_lower low,?_,?_⟩
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    exact up.trans_eq (by ring)
  · apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
    exact err.trans_eq (by ring)

/-- The certified polynomial inequalities bound both the approximant and
the residual in the half-Gaussian differential equation. -/
theorem approx_bounds (hl : Nonnegative lowerForm) (hu : Nonnegative upperForm)
    (he : Nonnegative errorForm) (z : ℂ) (hz : -(11/20)*|z.im| ≤ z.re) :
    HasDerivAt approx (slope z) z ∧ ‖1+slope z-z*approx z‖ ≤ 12/10000 ∧
    87/100 ≤ (1+‖z‖)*‖approx z‖ ∧ ‖approx z‖ ≤ 2 := by
  have hne := denominator_ne_zero hz
  have hdn : 0 < ‖z+5‖ := norm_pos_iff.mpr hne
  obtain ⟨low,up,err⟩ : 870000000*‖z+5‖^18 ≤ (1+‖z‖)*‖numerator z‖ ∧
      ‖numerator z‖ ≤ 2000000000*‖z+5‖^18 ∧ ‖remainder z‖ ≤ 1200000*‖z+5‖^19 := by
    by_cases hi : 0 ≤ z.im
    · rw [abs_of_nonneg hi] at hz; exact upper_bounds hl hu he hz hi
    · have hn := le_of_not_ge hi
      rw [abs_of_nonpos hn] at hz
      have h1 : numerator (conj z) = conj (numerator z) := by simp [numerator,map_ofNat]
      have h2 : remainder (conj z) = conj (remainder z) := by simp [remainder,map_ofNat]
      have h3 : conj z+5 = conj (z+5) := by simp [map_ofNat]
      simpa only [h1,h2,h3,Complex.norm_conj] using upper_bounds hl hu he
        (z := conj z) (by simpa using hz) (by simpa using hn)
  have hc : 1+slope z-z*approx z = remainder z/(1000000000*(z+5)^19) := by dsimp [slope]; ring
  have hN : ‖approx z‖ = ‖numerator z‖/(1000000000*‖z+5‖^18) := by
    simp [approx,norm_div,norm_mul,norm_pow]
  refine ⟨hasDerivAt_approx hne,?_,?_,?_⟩
  · rw [hc,norm_div,norm_mul,norm_pow,Complex.norm_ofNat,div_le_iff₀ (by positivity)]
    linarith
  · rw [hN,← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith
  · rw [hN,div_le_iff₀ (by positivity)]
    linarith

end Borcea.EndpointWideGaussian
