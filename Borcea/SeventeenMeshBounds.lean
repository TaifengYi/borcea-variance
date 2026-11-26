import Borcea.SeventeenWeightedBounds
import Borcea.SeventeenMesh90
import Borcea.SeventeenMesh91
import Borcea.SeventeenMesh93
import Borcea.SeventeenMesh96
import Borcea.SeventeenMesh100
import Borcea.SeventeenMesh105

namespace Borcea.FiniteExclusions.SharpLog
open BorceaVariance FiniteCells

/-- The marked inequality at every exponent at least 17/10 in these ninety consecutive degrees. -/
theorem degrees90to179_bound {n : ℕ} (hn : 90 ≤ n) (hN : n ≤ 179) {p : ℝ} (hp : 17/10 ≤ p) :
    DegreeBound n p := by
  by_cases h110 : 110 ≤ n
  · exact degrees110to179_bound h110 hN hp
  by_cases h105 : 105 ≤ n
  · exact mesh105to109_bound h105 (by omega) hp
  by_cases h100 : 100 ≤ n
  · exact mesh100to104_bound h100 (by omega) hp
  by_cases h96 : 96 ≤ n
  · exact mesh96to99_bound h96 (by omega) hp
  by_cases h93 : 93 ≤ n
  · exact mesh93to95_bound h93 (by omega) hp
  by_cases h91 : 91 ≤ n
  · exact mesh91to92_bound h91 (by omega) hp
  exact mesh90to90_bound hn (by omega) hp

end Borcea.FiniteExclusions.SharpLog
