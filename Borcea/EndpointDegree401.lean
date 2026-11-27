import Borcea.EndpointDegreeInnerReduction401
import Borcea.EndpointInnerLowPositive300

namespace Borcea
open BorceaVariance

theorem endpoint_degreeBound_from401 {m : ℕ} (hm : 400≤m) {p : ℝ} (hp : 1≤p) :
    DegreeBound (m+1) p := by
  by_cases large : 1000≤m
  · exact endpoint_degreeBound_from1001 large hp
  apply endpoint_degreeBound_of_inner_from401 hm hp
  intro z i a v ζ hζ ha hA pos
  exact v.inner_positive_fifth_to_nineteen_fiftieths (by omega) (by omega) ζ hζ ha hA pos

end Borcea
#print axioms Borcea.endpoint_degreeBound_from401
