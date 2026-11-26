import Borcea.CriticalRayPureMoment
import Borcea.LowDegreeCoverPhysical

namespace Borcea.LowDegreeCover
open BorceaVariance FiniteExclusions FiniteExclusions.CriticalRayCertificate

/-- Hölder at the critical reciprocals retains the centered variance loss.
Raising to the eleventh power leaves an integer-power inequality. -/
theorem Configuration.factor_pow_eleven {m : ℕ} (hm : 0<m) (w : Configuration m)
    (hz : ∑j, w.z j = 0) (c : ℂ) (hc : ∑j, ‖w.z j-c‖^(17/10:ℝ)≤(m+1:ℕ))
    {T : ℝ} (ht : criticalBudget1710 false m ((∑ j,‖w.z j‖^2)/((m:ℝ)+1)) ≤ T) :
    (factorMean w.q w.a 1)^11 ≤ T^7*(secondMoment w.q)^4 := by
  have h := seventeenTenths_criticalSharp (by omega : 2≤m+1) w.z c hz hc
  rw [←w.enumeration] at h
  simp only [Multiset.map_coe,Multiset.sum_coe,List.map_ofFn,List.sum_ofFn,Function.comp_def,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_right] at h
  have ht' : (∑ j,‖w.critical j‖^(11/7:ℝ))/(m:ℝ) ≤ T := h.trans ht
  have nonneg : 0≤(∑ j,‖w.critical j‖^(11/7:ℝ))/(m:ℝ) := by positivity
  have hT := nonneg.trans ht'
  have s0 := QuadraticTangZhang.secondMoment_nonneg w.q
  have hb := factor_mean_holder_power hm w.a w.critical
    (by constructor <;> norm_num : (11/7:ℝ).HolderConjugate (11/4))
    (by norm_num) (fun j => (w.far j).le)
  change factorMean w.q w.a 1 ≤ _ * (secondMoment w.q)^_ at hb
  norm_num only [show (1/(11/7):ℝ)=7/11 by norm_num,show (1/(11/4):ℝ)=4/11 by norm_num] at hb
  have bound := hb.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow nonneg ht' (by norm_num : (0:ℝ)≤7/11))
    (Real.rpow_nonneg s0 (4/11)))
  have fp : 0≤factorMean w.q w.a 1 := by unfold factorMean; positivity
  have x := pow_le_pow_left₀ fp bound 11
  rw [mul_pow,← Real.rpow_mul_natCast hT,← Real.rpow_mul_natCast s0] at x
  norm_num at x
  exact x

/-- A uniform rational moment cap in degrees at most forty. -/
theorem uniform_primary_budget {m : ℕ} (hm : 0<m) (h40 : m≤39) {U : ℝ} (hu : 1≤U) :
    criticalBudget1710 false m U ≤ 1-(22/49)*(9/25)/(m:ℝ) := by
  have hnum : (9/25:ℝ)^11*(((m:ℝ)+1)^3) ≤ 1 := by
    have hle : (m:ℝ)+1≤40 := by exact_mod_cast (show m+1≤40 by omega)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 3) (by positivity)).trans (by norm_num)
  simpa only [mul_one] using primary_budget_le hm (M:=m) le_rfl zero_le_one hu
    (by norm_num : (0:ℝ)≤9/25) hnum

end Borcea.LowDegreeCover
