import Borcea.EndpointDegreeTwoThousand
import Borcea.EndpointInnerRatio1500
import Borcea.EndpointBridgeHigh1000

namespace Borcea
open BorceaVariance

/-- The first-variance bound and all larger real exponents in degrees at least 1501. -/
theorem endpoint_degreeBound_from1501 {m : ℕ} (hm : 1500≤m)
    {p : ℝ} (hp : 1≤p) : DegreeBound (m+1) p := by
  by_cases previous : 2000≤m
  · exact endpoint_degreeBound_from2001 previous hp
  apply endpoint_degreeBound_of_interior (by omega) hp
  intro z i a v ζ hζ ha hA hμ
  have ha6 : a≤6 := by linarith only [hA]
  by_cases moderate : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)
  · exact v.compact_moderate_hundredth_1500 hm ζ hζ (by linarith only [ha]) ha6 hμ moderate
  have lo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re := by
    linarith only [le_of_not_ge moderate]
  by_cases inner : a≤19/50
  · exact v.inner_ratio_from1500 hm (by omega) ζ hζ ha inner lo
  by_cases high : 7/20*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re
  · exact v.compact_ratio_high_1000 (by omega) ζ hζ (by linarith only [le_of_not_ge inner]) ha6 high
      (v.six_deviation_gt_from300 (by omega) ha6 ζ hζ).le
  exact v.medium_ratio_from1000 (by omega) (by omega) ζ hζ (by linarith only [le_of_not_ge inner]) hA lo (le_of_not_ge high)

end Borcea

#print axioms Borcea.endpoint_degreeBound_from1501