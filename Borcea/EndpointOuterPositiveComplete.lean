import Borcea.EndpointOuterPositiveRow
import Borcea.EndpointOuterPositiveTwoToFour
import Borcea.EndpointOuterPositiveBank4
import Borcea.EndpointOuterPositiveBank5

namespace Borcea
open BorceaVariance OuterPositive

/-- The signed segment and finite Gaussian windows exclude the remaining
low-positive moderate drift on the outer compact annulus in degrees from 300. -/
theorem EndpointViolation.outer_low_positive_from300 {m : ℕ} (hm : 299≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 2≤a) (ha6 : a≤6) (hlo : 1/300≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤1/100)
    (scale : 6*(mean (reciprocalFamily a ζ)).re≤a*secondMoment (reciprocalFamily a ζ)) : False := by
  have finish (L U : ℚ) (cov : Covered ⟨⟨L,U⟩,⟨35,5000⟩,⟨0,17/200⟩,⟨0,23/100⟩⟩)
      (hl : (L:ℝ)≤a) (hu : a≤(U:ℝ)) : False :=
    v.outer_low_positive_from300_of_row cov hm ζ hζ hl hu ha ha6 hlo hhi scale
  rcases le_total a 4 with h4|h4
  · exact v.outer_low_positive_two_to_four_from300 hm ζ hζ ha h4 hlo hhi scale
  rcases le_total a 5 with h5|h5
  · exact finish 4 5 radius4Covered (by simpa using h4) (by simpa using h5)
  exact finish 5 6 radius5Covered (by simpa using h5) (by simpa using ha6)

end Borcea
