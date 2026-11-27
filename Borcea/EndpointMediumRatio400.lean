import Borcea.EndpointMedium400.Part11
import Borcea.EndpointDegreeThreeThousandFiveHundred

namespace Borcea
open BorceaVariance MediumShape

/-- The middle-ratio exclusion for degree at least 401 and radius from two fifths to nine quarters. -/
theorem EndpointViolation.medium_ratio_from400 {m : ℕ} (hm : 400≤m)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 2/5≤a) (hA : a≤9/4)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤7/20*a*secondMoment (reciprocalFamily a ζ)) : False := by
  by_cases large : 3500≤m
  · exact (degreeBound_endpoint_iff_no_violation (by omega : 149≤m+1)).mp
      (endpoint_degreeBound_from3501 large (le_refl 1)) ⟨z,i,a,v⟩
  by_cases mid : 500≤m
  · exact v.medium_ratio_from500 mid (by omega) ζ hζ (by linarith only [ha]) hA hlo hhi
  apply exclude_degree_receipt (by omega) hm v ζ hζ hA _ _ _ _ _ _ _ Band400.r1
  · constructor <;> push_cast <;> linarith only [ha,hA]
  · constructor <;> simp only [Rat.cast_ofNat] <;> exact_mod_cast (by omega : _)
  · push_cast;linarith only [hlo]
  · push_cast;exact hhi

end Borcea

#print axioms Borcea.EndpointViolation.medium_ratio_from400
