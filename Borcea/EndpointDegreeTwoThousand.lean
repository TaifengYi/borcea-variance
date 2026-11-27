import Borcea.EndpointDegreeThreeThousandFiveHundred
import Borcea.EndpointRange300Assembly
import Borcea.EndpointMiddlePositive1500
import Borcea.EndpointInnerRatio2000
import Borcea.EndpointBridgeHigh2000
import Borcea.EndpointMediumRatio1000

namespace Borcea
open BorceaVariance

/-- The empirical variance bound for every real exponent at least one in degree at least 2001. -/
theorem endpoint_degreeBound_from2001 {m : ℕ} (hm : 2000≤m)
    {p : ℝ} (hp : 1≤p) : DegreeBound (m+1) p := by
  by_cases big : 3500≤m
  · exact endpoint_degreeBound_from3501 big hp
  apply endpoint_degreeBound_of_interior (by omega) hp
  intro z i a v ζ hζ ha hA hμ
  have ha6 : a≤6 := by linarith only [hA]
  by_cases mod : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)
  · exact v.compact_moderate_hundredth_1500 (by omega) ζ hζ (by linarith only [ha]) ha6 hμ mod
  have lo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re := by
    linarith only [le_of_not_ge mod]
  by_cases sm : a≤38/100
  · exact v.inner_ratio_from2000 (by omega) (by omega) ζ hζ ha (by linarith only [sm]) lo
  by_cases hi : 7/20*a*secondMoment (reciprocalFamily a ζ)≤(mean (reciprocalFamily a ζ)).re
  · exact v.compact_ratio_high_2000 (by omega) ζ hζ (le_of_not_ge sm) ha6 hi
      (v.six_deviation_gt_from300 (by omega) ha6 ζ hζ).le
  exact v.medium_ratio_from1000 (by omega) (by omega) ζ hζ (le_of_not_ge sm) hA lo (le_of_not_ge hi)

end Borcea

#print axioms Borcea.endpoint_degreeBound_from2001
