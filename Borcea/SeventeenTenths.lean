import Borcea.MomentChecker
import Borcea.FiveThirdsCritical
import Borcea.SeventeenTenthsWitnesses

namespace Borcea.MomentCertificate

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
/-- Exact polynomial inequality underlying the sharp 11/7 moment. With
s=(a-b)² and v=ab the difference has nonnegative coefficients. -/
private theorem elevenSevenths_polynomial {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*b)^9*(a^4+b^4)^17*(a^10+b^10)^11 ≤ (a^7+b^7)^28 := by
  let s := (a-b)^2
  let v := a*b
  have hs : 0 ≤ s := sq_nonneg _
  have hv : 0 ≤ v := mul_nonneg ha hb
  have p₄ : a^4+b^4 = s^2+4*s*v+2*v^2 := by dsimp [s,v]; ring
  have p₇ : a^7+b^7 = (a+b)*(s^3+5*s^2*v+6*s*v^2+v^3) := by dsimp [s,v]; ring
  have p₁₀ : a^10+b^10 = s^5+10*s^4*v+35*s^3*v^2+50*s^2*v^3+25*s*v^4+2*v^5 := by
    dsimp [s,v]; ring
  have p₂ : (a+b)^28 = (s+4*v)^14 := by
    rw [show 28=2*14 by decide,pow_mul,show (a+b)^2=s+4*v by dsimp [s,v];ring]
  rw [p₄,p₇,p₁₀,mul_pow (a+b) _ 28,p₂]
  change v^9*_^17*_^11 ≤ _^14*_^28
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem seventeenTenths_sharpCoefficient (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x+y=1) :
    momentCoefficientAt (17/10) (17/7) (11/7) x y ≤ 1 := by
  have he := elevenSevenths_polynomial (a := x^(1/7:ℝ)) (b := y^(1/7:ℝ))
    (Real.rpow_nonneg hx _) (Real.rpow_nonneg hy _)
  rw [← Real.mul_rpow hx hy] at he
  simp only [← Real.rpow_mul_natCast hx,← Real.rpow_mul_natCast hy,
    ← Real.rpow_mul_natCast (mul_nonneg hx hy)] at he
  norm_num at he
  rw [hxy,one_pow] at he
  apply (pow_le_pow_iff_left₀ (show 0 ≤ momentCoefficientAt (17/10) (17/7) (11/7) x y by
    unfold momentCoefficientAt; positivity) zero_le_one (by decide : (17:ℕ) ≠ 0)).mp
  unfold momentCoefficientAt
  norm_num
  simp only [mul_pow,← Real.rpow_mul_natCast (mul_nonneg hx hy),
    ← Real.rpow_mul_natCast (by positivity : 0 ≤ x^(10/7:ℝ)+y^(10/7:ℝ))]
  norm_num
  exact he

theorem seventeenTenths_sharpBudget {n : ℕ} (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i=0) (hc : ∑ i, ‖z i-c‖^(17/10:ℝ) ≤ n) :
    ∑ i, ‖z i‖^(11/7:ℝ) ≤ n := by
  have hpq : (17/10:ℝ).HolderConjugate (17/7:ℝ) := by constructor <;> norm_num
  have ht : TwoPointControl (11/7) 1 (1/(17/10)*(11/7)) (17/10) :=
    twoPointControl_of_coefficient_at hpq (by norm_num) (by norm_num) seventeenTenths_sharpCoefficient
  simpa only [one_mul] using centeredMoment_of_twoPointAt (by norm_num) (by norm_num)
    (by norm_num) zero_le_one (by norm_num) (by norm_num) ht z c hz hc

private def spec : MomentTest :=
  ⟨⟨3,85,by decide⟩, ⟨16,25,by decide⟩, ⟨10,7,by decide⟩, ⟨287,425,by decide⟩, ⟨101,100,by decide⟩⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem verified : spec.cover 0 seventeenTenthsCells = true := by decide +kernel

/-- The 546 dyadic intervals cover all two-point weights by reflection. -/
theorem seventeenTenths_secondBudget {n : ℕ} (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i=0) (hc : ∑ i, ‖z i-c‖^(17/10:ℝ) ≤ n) :
    ∑ i, ‖z i‖^(41/25:ℝ) ≤ (101/100:ℝ)*n := by
  have hpq : (17/10:ℝ).HolderConjugate (17/7:ℝ) := by constructor <;> norm_num
  have ht : TwoPointControl (41/25) (101/100) (1/(17/10)*(41/25)) (17/10) := by
    apply twoPointControl_of_coefficient_at hpq (by norm_num) (by norm_num)
    intro x y hx hy hxy
    have hs := (spec.ratio_lt verified (by decide) hx (by linarith)).le
    rw [MomentTest.ratio,show 1-x=y by linarith] at hs
    norm_num [spec,PowerFraction.val] at hs
    norm_num [momentCoefficientAt]
    exact hs
  exact centeredMoment_of_twoPointAt (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ht z c hz hc

end Borcea.MomentCertificate
