import Borcea.EndpointModerateTwentyEightFrom300
import Borcea.EndpointInnerModerateComplete
import Borcea.EndpointInterior300Complete
import Borcea.EndpointMidModerate300
import Borcea.EndpointRange300Assembly

namespace Borcea
open BorceaVariance

/-- A violation on the remaining marked-radius interval in degree at least 300
must have real reciprocal drift greater than one sixth of the scaled second moment. -/
theorem EndpointViolation.interior_drift_gt_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots)
    (ha : 1/10 ≤ a) (hA : a ≤ 9/4) :
    a * secondMoment (reciprocalFamily a ζ) < 6 * (mean (reciprocalFamily a ζ)).re := by
  by_contra! low
  by_cases small : a ≤ 7/25
  · exact v.moderate_twenty_eight_from300 hm ha small ζ hζ low
  have positive : 1/100 ≤ (mean (reciprocalFamily a ζ)).re := by
    by_contra! h
    have out := v.hundredth_radius_gt_six_from300 hm ζ hζ h.le
    linarith only [out,hA]
  by_cases inner : a ≤ 2/5
  · exact ScaledDrift.InnerModerate.physical hm ScaledDrift.InnerModerate.covers
      v ζ hζ (le_of_not_ge small) inner positive low
  by_cases mid : a ≤ 3/2
  · exact v.moderate_two_fifths_to_three_halves hm ζ hζ (le_of_not_ge inner) mid low
  exact v.middle_annulus_moderate_from300 hm ζ hζ (le_of_not_ge mid) hA positive low

/-- Every normalized violation from degree 300 lies in the positive-drift branch. -/
theorem EndpointViolation.drift_gt_from300 {m : ℕ} (hm : 299 ≤ m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ) : Multiset ℂ) = (rootPoly z).derivative.roots) :
    a * secondMoment (reciprocalFamily a ζ) < 6 * (mean (reciprocalFamily a ζ)).re :=
  v.interior_drift_gt_from300 hm ζ hζ
    (by linarith only [v.radius_gt_105_milli_from300 hm ζ hζ])
    (v.radius_lt_nine_quarters_from300 hm).le

end Borcea

#print axioms Borcea.EndpointViolation.drift_gt_from300
