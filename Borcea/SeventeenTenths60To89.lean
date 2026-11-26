import Borcea.RangeBridgeBoxes60
import Borcea.RangeBridgeBoxes61
import Borcea.RangeBridgeBoxes64
import Borcea.RangeBridgeBoxes68
import Borcea.RangeBridgeBoxes72
import Borcea.RangeBridgeBoxes78

namespace Borcea
open FiniteExclusions.RangeBridge

/-- The 17/10 range from degree 60 through 89 follows from six common
quadratic primitive and critical first-moment certificates. -/
theorem degreeBound_seventeenTenths_60_to_89 {n : ℕ} (hn : 60≤n) (hN : n≤89)
    {p : ℝ} (hp : 17/10≤p) : DegreeBound n p := by
  by_cases h60 : n≤60
  · exact Band60To60.boxes60to60_bound hn h60 hp
  by_cases h63 : n≤63
  · exact Band61To63.boxes61to63_bound (by omega) h63 hp
  by_cases h67 : n≤67
  · exact Band64To67.boxes64to67_bound (by omega) h67 hp
  by_cases h71 : n≤71
  · exact Band68To71.boxes68to71_bound (by omega) h71 hp
  by_cases h77 : n≤77
  · exact Band72To77.boxes72to77_bound (by omega) h77 hp
  · exact Band78To89.boxes78to89_bound (by omega) hN hp

end Borcea
