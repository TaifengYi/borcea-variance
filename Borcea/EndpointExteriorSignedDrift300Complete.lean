import Borcea.EndpointExteriorSignedDrift300
import Borcea.EndpointExteriorFineChecks

namespace Borcea

/-- The reciprocal drift of any exterior violation in degree at least 300. -/
theorem EndpointViolation.exterior_drift_lt_shifted_level {n : ℕ} (hn : 300≤n)
    {z : Fin n → ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) (ha : 6≤a)
    (hKmin : 21≤((n:ℝ)-1)/a) (hKmax : ((n:ℝ)-1)/a<350) :
    ((rootPoly z).derivative.roots.map (fun v => (((a:ℂ)-v)⁻¹).re)).sum <
      (ExteriorFineGrid.level ⌊((((n:ℝ)-1)/a)-21)/10⌋₊:ℝ)+1 :=
  V.exterior_drift_lt_shifted_level_of_grid ExteriorFineGrid.good_of_range hn ha hKmin hKmax

end Borcea
