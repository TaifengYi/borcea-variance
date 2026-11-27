import Borcea.EndpointPositiveReduction
import Borcea.EndpointMiddlePositive3000
import Borcea.EndpointBridgeMiddle4000
import Borcea.EndpointBridgeHigh4000
import Borcea.EndpointInnerRatio4000

namespace Borcea
open BorceaVariance

/-- The Borcea variance bound for every real exponent at least one and
every polynomial degree at least 4001. -/
theorem endpoint_degreeBound_from4001 {m : ℕ} (hm : 4000 ≤ m)
    {p : ℝ} (hp : 1 ≤ p) : DegreeBound (m+1) p := by
  intro z i
  by_contra bad
  obtain ⟨y,a,v⟩ := normalize_endpoint_violation (by omega : 149 ≤ m+1) hp z i bad
  have hcard : (rootPoly y).derivative.roots.card = m := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,Polynomial.natDegree_derivative]
    simp [rootPoly]
  have enum := BorceaVariance.multiset_fin_enumeration (rootPoly y).derivative.roots
  rw [hcard] at enum
  obtain ⟨ζ,hζ⟩ := enum
  have ha := (v.tenth_radius_gt_from300 (by omega) ζ hζ).le
  have hA := (v.radius_lt_six_4000 (by omega)).le
  have hμ := v.real_mean_gt_hundredth_from4000 (by omega) ζ hζ
  by_cases moderate : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)
  · exact v.compact_moderate_hundredth_3000 (by omega) ζ hζ ha hA hμ.le moderate
  have lo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re := by linarith only [le_of_not_ge moderate]
  by_cases big : 6000≤m
  · exact (not_lt_of_ge lo) (v.positive_window_from6001 big ζ hζ).2
  by_cases inner : a≤38/100
  · exact v.inner_ratio_from4000 hm (by omega) ζ hζ ha inner lo
  rcases le_total (mean (reciprocalFamily a ζ)).re (7/20*a*secondMoment (reciprocalFamily a ζ)) with mid | high
  · exact v.outer_ratio_middle_4000 hm ζ hζ (le_of_not_ge inner) hA lo mid
  · exact v.compact_ratio_high_4000 hm ζ hζ (le_of_not_ge inner) hA high (v.six_deviation_gt_from300 (by omega) hA ζ hζ).le

end Borcea
