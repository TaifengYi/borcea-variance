import Borcea.EndpointFourToFiveTwentyFifths
import Borcea.EndpointSmallSixteenWeighted

namespace Borcea
open BorceaVariance

/-- Every normalized violation from degree 300 through degree 1001 has marked radius strictly greater than one fifth. -/
theorem EndpointViolation.radius_gt_fifth_up_to1001 {m : ℕ} (hm : 299≤m) (hu : m≤1000)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) :
    1/5<a := by
  by_contra! hA
  exact v.no_four_twentyfifths_to_one_fifth hm hu ζ hζ
    (by linarith only [v.radius_gt_sixteen_weighted_up_to1001 hm hu ζ hζ]) hA
end Borcea

#print axioms Borcea.EndpointViolation.radius_gt_fifth_up_to1001