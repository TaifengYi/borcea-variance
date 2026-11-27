import Borcea.EndpointArchiveBoundedCutoff
import Borcea.EndpointArchiveEnhancedReceipts
import Borcea.EndpointExteriorSharpDriftBands

namespace Borcea
open ArchiveSymbol

/-- The only remaining inputs on the bounded exterior annulus are the
finite rational scalar checks at the listed cutoff windows. -/
theorem EndpointViolation.bounded_exterior_of_scalar_checks {n : ℕ} (hn : 300≤n)
    {z : Fin n→ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) (ha6 : 6≤a) (ha13 : a≤13)
    (checks : ∀ s∈BoundedWindows.sectors,s.checked) : False :=
  V.bounded_exterior_of_checks hn ha6 ha13 checks (fun _ hp hu=>enhanced_disks hp hu)
    (V.exterior_drift_lt_sharp_bands hn ha6)

end Borcea
