import Borcea.EndpointArchiveBoundedChecks.All
import Borcea.EndpointArchiveBoundedReduction
import Borcea.EndpointArchiveThirteenComplete

namespace Borcea
open ArchiveSymbol

/-- All exterior radii are ruled out by the two signed-collision window families. -/
theorem EndpointViolation.radius_lt_six_archive_300 {n : ℕ} (hn : 300≤n)
    {z : Fin n→ℂ} {i : Fin n} {a : ℝ} (V : EndpointViolation z i a) : a<6 := by
  by_contra! ha6
  exact V.bounded_exterior_of_scalar_checks hn ha6 (V.radius_lt_thirteen_300 hn).le BoundedWindows.checked

end Borcea
