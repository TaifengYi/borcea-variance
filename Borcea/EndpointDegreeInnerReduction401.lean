import Borcea.EndpointFourToFiveTwentyFifths
import Borcea.EndpointSmallSixteenWeighted
import Borcea.EndpointModerateFrom300
import Borcea.EndpointDegree1001
import Borcea.EndpointOuterTwoFifths401
import Borcea.EndpointMediumTwoFifthsBridge

namespace Borcea
open BorceaVariance

/-- For degrees 401 through 1000 only positive real drift on the inner annulus remains. -/
theorem endpoint_degreeBound_of_inner_from401 {m : ℕ} (hm : 400≤m)
    {p : ℝ} (hp : 1≤p)
    (inner : ∀ {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
      (ζ : Fin m→ℂ), ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots →
      1/5≤a → a≤19/50 →
      a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re → False) :
    DegreeBound (m+1) p := by
  by_cases large : 1000≤m
  · exact endpoint_degreeBound_from1001 large hp
  apply endpoint_degreeBound_of_interior (by omega) hp
  intro z i a v ζ hζ ha hA re
  have cap := (v.radius_lt_two_fifths_from401 (by omega)).le
  have ha6 : a≤6 := by linarith only [cap]
  have drift := v.drift_gt_from300 (by omega) ζ hζ
  have lo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re := by
    linarith only [drift]
  have aMin := v.radius_gt_sixteen_weighted_up_to1001 (by omega) (by omega) ζ hζ
  have fifth : 1/5≤a := by
    by_contra! low
    exact v.no_four_twentyfifths_to_one_fifth (by omega) (by omega) ζ hζ (by linarith only [aMin]) low.le
  by_cases small : a≤19/50
  · exact inner v ζ hζ fifth small lo
  have low := le_of_not_ge small
  rcases le_total ((mean (reciprocalFamily a ζ)).re) (7/20*a*secondMoment (reciprocalFamily a ζ)) with mid|hi
  · by_cases bigger : 500≤m
    · exact v.medium_ratio_from500 bigger (by omega) ζ hζ (by linarith only [low]) hA lo mid
    · exact v.medium_ratio_two_fifths_bridge (by omega) (by omega) ζ hζ low cap lo mid
  · exact v.compact_ratio_high_399 (by omega) ζ hζ (by linarith only [low]) ha6 hi
      (v.six_deviation_gt_from300 (by omega) ha6 ζ hζ).le

end Borcea
#print axioms Borcea.endpoint_degreeBound_of_inner_from401