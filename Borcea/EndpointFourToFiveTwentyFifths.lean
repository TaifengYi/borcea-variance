import Borcea.EndpointInnerLowMassSound
import Borcea.EndpointInnerLowBank.FifthMassFlatAll
import Borcea.EndpointSmallRadius1001

namespace Borcea
open BorceaVariance FiniteCells InnerRadial

/-- The ring from four twenty-fifths through one fifth is excluded throughout degrees 300 to 1001. -/
theorem EndpointViolation.no_four_twentyfifths_to_one_fifth {m : ℕ} (hm : 299≤m) (hu : m≤1000)
    {z : Fin (m+1)→ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m→ℂ) (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots)
    (ha : 4/25≤a) (hA : a≤1/5) : False := by
  have ml : (299:ℝ)≤m := by exact_mod_cast hm
  have mu : (m:ℝ)≤1000 := by exact_mod_cast hu
  apply v.small_radius_bank hm ζ hζ (by linarith only [ha]) hA _ _ FifthMassRootC000.valid
  · constructor <;> norm_num <;> linarith only [ha,hA]
  · constructor <;> norm_num <;> linarith only [ml,mu]

end Borcea
#print axioms Borcea.EndpointViolation.no_four_twentyfifths_to_one_fifth