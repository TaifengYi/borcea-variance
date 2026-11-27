import Borcea.EndpointDegreeFourThousand
import Borcea.EndpointArchiveExterior300
import Borcea.EndpointBridgeHigh3000
import Borcea.EndpointBridgeMiddle3000
import Borcea.EndpointBridgeMiddle3500
import Borcea.EndpointInnerRatio3500
import Borcea.EndpointBridgeRadius105
import Borcea.EndpointOuterShape600

namespace Borcea
open BorceaVariance

/-- The Borcea variance bound for every real exponent at least one and
every polynomial degree at least 3501. -/
theorem endpoint_degreeBound_from3501 {m : ℕ} (hm : 3500 ≤ m)
    {p : ℝ} (hp : 1 ≤ p) : DegreeBound (m+1) p := by
  by_cases big : 4000≤m
  · exact endpoint_degreeBound_from4001 big hp
  intro z i
  by_contra bad
  obtain ⟨y,a,v⟩ := normalize_endpoint_violation (by omega : 149 ≤ m+1) hp z i bad
  have hcard : (rootPoly y).derivative.roots.card = m := by
    rw [← (IsAlgClosed.splits _).natDegree_eq_card_roots,Polynomial.natDegree_derivative]
    simp [rootPoly]
  have enum := BorceaVariance.multiset_fin_enumeration (rootPoly y).derivative.roots
  rw [hcard] at enum
  obtain ⟨ζ,hζ⟩ := enum
  have ha := (v.radius_gt_105_milli_from300 (by omega) ζ hζ).le
  have ha₁ : 1/10≤a := by linarith only [ha]
  have hA := (v.radius_lt_six_archive_300 (by omega)).le
  have hμ : 1/100<(mean (reciprocalFamily a ζ)).re := by
    by_contra! low
    exact (v.hundredth_radius_gt_six_from300 (by omega) ζ hζ low).not_ge hA
  by_cases moderate : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)
  · exact v.compact_moderate_hundredth_3000 (by omega) ζ hζ ha₁ hA hμ.le moderate
  have lo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re := by linarith only [le_of_not_ge moderate]
  by_cases inner : a≤38/100
  · exact v.inner_ratio_from3500 hm (by omega) ζ hζ (by linarith only [ha]) inner lo
  by_cases high : 7/20*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re
  · exact v.compact_ratio_high_3000 (by omega) ζ hζ (le_of_not_ge inner) hA high (v.six_deviation_gt_from300 (by omega) hA ζ hζ).le
  by_cases half : a≤1/2
  · exact v.outer_ratio_middle_3500 hm ζ hζ (le_of_not_ge inner) half lo (le_of_not_ge high)
  by_cases outer : a≤9/4
  · exact v.outer_ratio_middle_3000 (by omega) ζ hζ (le_of_not_ge half) outer lo (le_of_not_ge high)
  exact v.outer_annulus_600_to10001 (by omega) (by omega) ζ hζ (le_of_not_ge outer) hA

end Borcea
