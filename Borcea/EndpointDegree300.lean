import Borcea.EndpointDegree401
import Borcea.EndpointDegreeLowerAssembly
import Borcea.EndpointHighNinety299
import Borcea.EndpointMediumNear299
import Borcea.EndpointOuterChordPhysical

namespace Borcea
open BorceaVariance

/-- Theorem 2 for every degree from 300 and every real exponent at least one. -/
theorem endpoint_degreeBound_from300 {m : ℕ} (hm : 299≤m) {p : ℝ} (hp : 1≤p) :
    DegreeBound (m+1) p := by
  by_cases large : 400≤m
  · exact endpoint_degreeBound_from401 large hp
  apply endpoint_degreeBound_of_three_windows hm (by omega) hp
  · intro z i a v ζ hζ ha hA pos
    exact v.inner_positive_fifth_to_nineteen_fiftieths hm (by omega) ζ hζ ha hA pos
  · intro z i a v ζ hζ ha _ high
    exact v.high_ratio_from300 hm ζ hζ (by linarith only [ha]) high
  · intro z i a v ζ hζ ha hA lo hi
    rcases le_total a (53/40) with small|big
    · exact v.medium_near_from299 hm ζ hζ ha small lo hi
    · exact v.medium_outer_chord_from300 hm (by omega) ζ hζ big hA lo hi

end Borcea
#print axioms Borcea.endpoint_degreeBound_from300
