import Borcea.CentroidCriticalPhysical
import Borcea.CentroidCriticalTable
import Borcea.CriticalRayUniformPhysical

namespace Borcea.FiniteExclusions.CriticalCover
open BorceaVariance CriticalRayCertificate

theorem sharedFloor_supports : Supports sharedFloor := by
  intro m hm hM z i a ha hi c hz hcost ζ hζ hfar b hb hnorm
  apply sharedFloor_sound b hb
  · have h := Complex.abs_re_le_norm (mean (reciprocalFamily a ζ))
    linarith only [neg_abs_le ((mean (reciprocalFamily a ζ)).re),h,hnorm]
  · intro j side hal hah
    have ha4 : a≤4 := by
      have v : (j.val:ℝ)<160 := by exact_mod_cast j.isLt
      linarith
    exact Uniform.physical_floor1710 hm hM a ha ha4 z c hz hcost ζ hζ hfar j side hal hah

end Borcea.FiniteExclusions.CriticalCover
