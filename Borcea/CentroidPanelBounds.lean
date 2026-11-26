import Borcea.RangeBridgeSums40
import Borcea.RangeBridgeSums41
import Borcea.RangeBridgeSums42
import Borcea.RangeBridgeSums44
import Borcea.RangeBridgeSums46
import Borcea.RangeBridgeSums48
import Borcea.RangeBridgeFixed50
import Borcea.RangeBridgeFixed53
import Borcea.RangeBridgeFixed57

namespace Borcea.FiniteExclusions.Panel
open RangeBridge

/-- Every degree from forty through fifty-nine at all exponents at least seventeen tenths. -/
theorem degrees40to59_bound {n : ℕ} (hn : 40≤n) (hN : n≤59) {p : ℝ} (hp : 17/10≤p) :
    DegreeBound n p := by
  by_cases h40 : n≤40
  · exact SumBand40To40.boxes40to40_bound (by omega) h40 hp
  by_cases h41 : n≤41
  · exact SumBand41To41.boxes41to41_bound (by omega) h41 hp
  by_cases h43 : n≤43
  · exact SumBand42To43.boxes42to43_bound (by omega) h43 hp
  by_cases h45 : n≤45
  · exact SumBand44To45.boxes44to45_bound (by omega) h45 hp
  by_cases h47 : n≤47
  · exact SumBand46To47.boxes46to47_bound (by omega) h47 hp
  by_cases h49 : n≤49
  · exact SumBand48To49.boxes48to49_bound (by omega) h49 hp
  by_cases h52 : n≤52
  · exact FixedBand50To52.boxes50to52_bound (by omega) h52 hp
  by_cases h56 : n≤56
  · exact FixedBand53To56.boxes53to56_bound (by omega) h56 hp
  exact FixedBand57To59.boxes57to59_bound (by omega) hN hp

end Borcea.FiniteExclusions.Panel
