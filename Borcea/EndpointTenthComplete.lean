import Borcea.EndpointHundredthComplete
import Borcea.EndpointTenthMidComplete
import Borcea.EndpointTenthLowAngle

namespace Borcea
open BorceaVariance

/-- Combining both angular ranges excludes the entire disk of radius one tenth. -/
theorem EndpointViolation.tenth_radius_gt_large {m : ℕ} (hm : 1000000≤m)
    {z : Fin (m+1) → ℂ} {i : Fin (m+1)} {a : ℝ} (v : EndpointViolation z i a)
    (ζ : Fin m → ℂ)
    (hζ : ((List.ofFn ζ : List ℂ):Multiset ℂ)=(rootPoly z).derivative.roots) : 1/10 < a := by
  by_contra! ha
  have hsmall := (v.hundredth_radius_gt_from149 (by omega)).le
  have hmR : 0 < (m:ℝ) := by exact_mod_cast (show 0<m by omega)
  by_cases hI : 75/1000 ≤ (∑ j,(reciprocalFamily a ζ j).im^2)/(m:ℝ)
  · exact v.tenth_high_angular_from_million hm hsmall ha ζ hζ hI
  exact v.tenth_low_angle_large_degree hm hsmall ha ζ hζ
    ((div_le_iff₀ hmR).mp (le_of_not_ge hI))

end Borcea
