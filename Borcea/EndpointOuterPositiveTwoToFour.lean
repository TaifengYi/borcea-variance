import Borcea.EndpointOuterPositiveRow
import Borcea.EndpointOuterPositiveBank2
import Borcea.EndpointOuterPositiveBank3

namespace Borcea
open BorceaVariance OuterPositive

/-- The signed segment and finite Gaussian windows exclude the remaining
low-positive moderate drift on the outer compact annulus in degrees from 300. -/
theorem EndpointViolation.outer_low_positive_two_to_four_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 2≤a) (ha4 : a≤4) (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100)
    (scale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  have finish (L U : ℚ) (cov : Covered ⟨⟨L,U⟩,⟨35,5000⟩,⟨0,17/200⟩,⟨0,23/100⟩⟩)
      (hl : (L:ℝ)≤a) (hu : a≤(U:ℝ)) : False :=
    v.outer_low_positive_from300_of_row cov hm ζ hζ hl hu ha (by linarith only [ha4]) hlo hhi scale
  rcases le_total a 3 with h3|h3
  · exact finish 2 3 radius2Covered (by simpa using ha) (by simpa using h3)
  exact finish 3 4 radius3Covered (by simpa using h3) (by simpa using ha4)

end Borcea
