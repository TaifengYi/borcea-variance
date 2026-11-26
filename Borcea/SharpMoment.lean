import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Borcea.MomentTransfer

/-! Sharp scalar estimate for the first centered exponent t = 19/13. -/

namespace Borcea.MomentCertificate

private def positiveFactor (u : ℝ) : ℝ :=
  49 + 147 * u^1 + 294 * u^2 + 490 * u^3 + 735 * u^4 +
  1029 * u^5 + 1619 * u^6 + 2505 * u^7 + 3687 * u^8 + 5165 * u^9 +
  6939 * u^10 + 9009 * u^11 + 11375 * u^12 + 13410 * u^13 + 15114 * u^14 +
  16487 * u^15 + 17529 * u^16 + 18240 * u^17 + 18620 * u^18 + 18240 * u^19 +
  17529 * u^20 + 16487 * u^21 + 15114 * u^22 + 13410 * u^23 + 11375 * u^24 +
  9009 * u^25 + 6939 * u^26 + 5165 * u^27 + 3687 * u^28 + 2505 * u^29 +
  1619 * u^30 + 1029 * u^31 + 735 * u^32 + 490 * u^33 + 294 * u^34 +
  147 * u^35 + 49 * u^36

private noncomputable def logRatio (u : ℝ) : ℝ :=
  49 * Real.log u + 33 * Real.log (1+u^6) + 19 * Real.log (1+u^20) - 52 * Real.log (1+u^13)

private theorem logRatio_deriv {u : ℝ} (hu : 0 < u) :
    HasDerivAt logRatio ((1-u)^3 * positiveFactor u /
      (u*(1+u^6)*(1+u^20)*(1+u^13))) u := by
  have h (k : ℕ) : HasDerivAt (fun x : ℝ => Real.log (1+x^k))
      ((k:ℝ)*u^(k-1)/(1+u^k)) u :=
    ((hasDerivAt_pow k u).const_add 1).log (by positivity)
  have he := (((Real.hasDerivAt_log hu.ne').const_mul 49).add ((h 6).const_mul 33)
    |>.add ((h 20).const_mul 19)) |>.sub ((h 13).const_mul 52)
  apply he.congr_deriv
  unfold positiveFactor
  norm_num
  field_simp
  ring

private theorem scalar_unit {u : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    u^49*(1+u^6)^33*(1+u^20)^19 ≤ (1+u^13)^52 := by
  rcases eq_or_lt_of_le hu with h | h
  · simp [← h]
  have hmono : MonotoneOn logRatio (Set.Ioc 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    · intro x hx
      exact (logRatio_deriv hx.1).continuousAt.continuousWithinAt
    · intro x hx
      exact (logRatio_deriv (interior_subset hx).1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(logRatio_deriv hx'.1).deriv]
      have hf : 0 ≤ positiveFactor x := by have hx0 := hx'.1; unfold positiveFactor; positivity
      have ht : 0 ≤ 1 - x := sub_nonneg.mpr hx'.2
      exact div_nonneg (mul_nonneg (pow_nonneg ht _) hf) (by have := hx'.1; positivity)
  have hc := hmono (show u ∈ Set.Ioc (0:ℝ) 1 from ⟨h,hu1⟩)
    (show (1:ℝ) ∈ Set.Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩) hu1
  simp [logRatio] at hc
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow, Nat.cast_ofNat]
  linarith

private theorem homogeneous_aux {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (a*b)^49*(a^6+b^6)^33*(a^20+b^20)^19 ≤ (a^13+b^13)^52 := by
  rcases eq_or_lt_of_le (ha.trans hab) with hb | hb
  · have : a=0 := by linarith
    simp [← hb, this]
  let u := a/b
  have hu : 0 ≤ u := div_nonneg ha hb.le
  have hu1 : u ≤ 1 := (div_le_one hb).2 hab
  have hab' : a=u*b := (div_mul_cancel₀ _ hb.ne').symm
  have haux (k : ℕ) : a^k+b^k = (1+u^k)*b^k := by
    rw [hab',mul_pow,add_mul,one_mul,add_comm]
  have he := mul_le_mul_of_nonneg_right (scalar_unit hu hu1) (show 0 ≤ b^676 by positivity)
  rw [haux 6,haux 20,haux 13,hab']
  simp only [mul_pow, ← pow_mul]
  generalize (1+u^6) = v at he ⊢
  generalize (1+u^20) = w at he ⊢
  generalize (1+u^13) = z at he ⊢
  have hleft : b^676 = b^49*b^49*b^(6*33)*b^(20*19) := by
    simp only [← pow_add]
  conv at he => lhs; rw [hleft]
  have reorder (p s q t r v : ℝ) : p*s*s*(q*t)*(r*v) = p*q*r*(s*s*t*v) := by ring
  calc
    _ = u^49*v^33*w^19*(b^49*b^49*b^(6*33)*b^(20*19)) := reorder _ _ _ _ _ _
    _ ≤ _ := he

/-- Homogeneous polynomial form of the sharp 19/13 scalar inequality. -/
theorem sharpMoment_polynomial {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a*b)^49*(a^6+b^6)^33*(a^20+b^20)^19 ≤ (a^13+b^13)^52 := by
  rcases le_total a b with h | h
  · exact homogeneous_aux ha h
  · simpa only [mul_comm b a, add_comm (b^6) (a^6), add_comm (b^20) (a^20),
      add_comm (b^13) (a^13)] using homogeneous_aux hb h

/-- The t = 19/13 coefficient is at most one for every pair of masses. -/
theorem sharpMoment_coefficient (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : x+y=1) :
    momentCoefficient (19/13) x y ≤ 1 := by
  have powroot (z : ℝ) (hz : 0 ≤ z) (k : ℕ) :
      (z^(1/13:ℝ))^k = z^((1/13:ℝ)*k) := (Real.rpow_mul_natCast hz _ _).symm
  have he := sharpMoment_polynomial (Real.rpow_nonneg hx (1/13:ℝ)) (Real.rpow_nonneg hy (1/13:ℝ))
  rw [← Real.mul_rpow hx hy] at he
  simp only [powroot x hx, powroot y hy, powroot (x*y) (mul_nonneg hx hy)] at he
  norm_num at he
  rw [hm,one_pow] at he
  apply (pow_le_pow_iff_left₀ (show 0 ≤ momentCoefficient (19/13) x y by
    unfold momentCoefficient; positivity) zero_le_one (by decide : (33:ℕ) ≠ 0)).mp
  unfold momentCoefficient
  simp only [mul_pow, one_pow]
  rw [← Real.rpow_mul_natCast (mul_nonneg hx hy), ← Real.rpow_mul_natCast (by positivity :
    0 ≤ x^(20/13:ℝ)+y^(20/13:ℝ))]
  norm_num
  exact he

/-- Sharp first centered moment budget in the normalized 33/20 proof. -/
theorem sharpCenteredMoment_budget {n : ℕ} (z : Fin n → ℂ) (c : ℂ)
    (hz : ∑ i, z i=0) (hc : ∑ i, ‖z i-c‖^(33/20:ℝ) ≤ n) :
    ∑ i, ‖z i‖^(19/13:ℝ) ≤ n := by
  have ht : TwoPointControl (19/13) 1 (20/33*(19/13)) :=
    twoPointControl_of_coefficient (by norm_num) (by norm_num) sharpMoment_coefficient
  simpa only [one_mul] using centeredMoment_of_twoPoint (by norm_num) zero_le_one
    (by norm_num) (by norm_num) ht z c hz hc

end Borcea.MomentCertificate
