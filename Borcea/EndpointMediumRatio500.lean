import Borcea.EndpointMediumRatio1000
import Borcea.EndpointMediumBand500

namespace Borcea
open BorceaVariance MediumShape

theorem EndpointViolation.medium_ratio_from500 {m : ℕ} (hm : 500≤m) (hmU : m≤3500)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 38/100≤a) (hA : a≤9/4)
    (hlo : a*secondMoment (reciprocalFamily a ζ)/6≤(mean (reciprocalFamily a ζ)).re)
    (hhi : (mean (reciprocalFamily a ζ)).re≤7/20*a*secondMoment (reciprocalFamily a ζ)) : False := by
  by_cases big : 1000≤m
  · exact v.medium_ratio_from1000 big hmU ζ hζ ha hA hlo hhi
  apply exclude_window (by omega) v ζ hζ hA _ _ _ _ _ _ _ Band500.covered
  · constructor <;> push_cast <;> linarith only [ha,hA]
  · constructor <;> simp only [Rat.cast_ofNat] <;> exact_mod_cast (by omega : _)
  · push_cast;linarith only [hlo]
  · push_cast;exact hhi

end Borcea

#print axioms Borcea.EndpointViolation.medium_ratio_from500
