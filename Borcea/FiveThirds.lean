import Borcea.MomentTransfer
import Borcea.MomentChecker
import Borcea.FiveThirdsWitnesses

/-! Sharp centered moment used in the finite-degree 5/3 certificate. -/

namespace Borcea.MomentCertificate

private theorem threeHalves_polynomial {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*b)^2*(a+b)^10*(a^3+b^3)^6 ≤ (a^2+b^2)^16 := by
  have h (s v : ℝ) (hs : 0 ≤ s) (hv : 0 ≤ v) :
      v^2*(s+4*v)^8*(s+v)^6 ≤ (s+2*v)^16 := by
    apply sub_nonneg.mp
    ring_nf
    positivity
  convert h ((a-b)^2) (a*b) (sq_nonneg _) (mul_nonneg ha hb) using 1 <;> ring

/-- For p=5/3 the centered 3/2-moment coefficient is at most one. -/
theorem fiveThirds_sharpCoefficient (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : x+y=1) :
    momentCoefficientAt (5/3) (5/2) (3/2) x y ≤ 1 := by
  have he := threeHalves_polynomial (a := x^(1/2:ℝ)) (b := y^(1/2:ℝ))
    (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)
  rw [← Real.mul_rpow hx hy] at he
  simp only [← Real.rpow_mul_natCast hx, ← Real.rpow_mul_natCast hy,
    ← Real.rpow_mul_natCast (mul_nonneg hx hy)] at he
  norm_num at he
  rw [hm,one_pow] at he
  apply (pow_le_pow_iff_left₀ (show 0 ≤ momentCoefficientAt (5/3) (5/2) (3/2) x y by
    unfold momentCoefficientAt; positivity) zero_le_one (by decide : (10:ℕ) ≠ 0)).mp
  unfold momentCoefficientAt
  norm_num
  simp only [mul_pow, ← Real.rpow_mul_natCast (mul_nonneg hx hy),
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ x^(3/2:ℝ)+y^(3/2:ℝ))]
  norm_num
  exact he

/-- The first of the two centered ordinary-root moment budgets at p=5/3. -/
theorem fiveThirds_sharpBudget {n : ℕ} (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i=0) (hc : ∑ i, ‖z i-c‖^(5/3:ℝ) ≤ n) :
    ∑ i, ‖z i‖^(3/2:ℝ) ≤ n := by
  have hpq : (5/3:ℝ).HolderConjugate (5/2:ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have ht : TwoPointControl (3/2) 1 (1/(5/3)*(3/2)) (5/3) :=
    twoPointControl_of_coefficient_at hpq (by norm_num) (by norm_num) fiveThirds_sharpCoefficient
  simpa only [one_mul] using centeredMoment_of_twoPointAt (by norm_num) (by norm_num)
    (by norm_num) zero_le_one (by norm_num) (by norm_num) ht z c hz hc

private def spec : MomentTest :=
  ⟨⟨2,125,by decide⟩, ⟨16,25,by decide⟩, ⟨3,2,by decide⟩, ⟨82,125,by decide⟩, ⟨259,250,by decide⟩⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem verified : spec.cover 0 fiveThirdsCells = true := by decide +kernel

/-- The second centered moment budget at p=5/3. The 629 rigorous dyadic
intervals include every two-point weight and both endpoints. -/
theorem fiveThirds_secondBudget {n : ℕ} (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i=0) (hc : ∑ i, ‖z i-c‖^(5/3:ℝ) ≤ n) :
    ∑ i, ‖z i‖^(41/25:ℝ) ≤ (259/250:ℝ)*n := by
  have hpq : (5/3:ℝ).HolderConjugate (5/2:ℝ) := by rw [Real.holderConjugate_iff]; norm_num
  have ht : TwoPointControl (41/25) (259/250) (1/(5/3)*(41/25)) (5/3) := by
    apply twoPointControl_of_coefficient_at hpq (by norm_num) (by norm_num)
    intro x y hx hy hm
    have hs := (spec.ratio_lt verified (by decide) hx (by linarith)).le
    rw [MomentTest.ratio, show 1-x=y by linarith] at hs
    norm_num [spec,PowerFraction.val] at hs
    norm_num [momentCoefficientAt]
    exact hs
  exact centeredMoment_of_twoPointAt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ht z c hz hc

end Borcea.MomentCertificate
