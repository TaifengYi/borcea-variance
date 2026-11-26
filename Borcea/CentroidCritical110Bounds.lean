import Borcea.CentroidCriticalBand110
import Borcea.CentroidCriticalBand118
import Borcea.CentroidCriticalUniformBridge
import Borcea.SeventeenFineBounds

namespace Borcea.FiniteExclusions.CriticalCover
open BorceaVariance SharpLog

/-- Two finite bands cover the fifteen degrees immediately below the fine log register. -/
theorem degrees110to179_bound {n : ℕ} (hn : 110≤n) (hN : n≤179) {p : ℝ} (hp : 17/10≤p) :
    DegreeBound n p := by
  by_cases fine : 125≤n
  · exact SharpLog.degrees125to179_bound fine hN hp
  have physical := normalized WideLog.supports sharedFloor_supports
  by_cases lower : n≤117
  · exact degreeBound_of_atlasWith _ physical band110Range band110Atlas band110_valid
      (by decide +kernel) hn lower hp
  exact degreeBound_of_atlasWith _ physical band118Range band118Atlas band118_valid
    (by decide +kernel) (by change 118≤n; omega) (by change n≤124; omega) hp

end Borcea.FiniteExclusions.CriticalCover
