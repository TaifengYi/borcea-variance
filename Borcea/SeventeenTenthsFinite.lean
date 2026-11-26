import Borcea.SeventeenTenthsVerified
import Borcea.RangeBridgeBoxes90
import Borcea.RangeBridgeBoxes78
import Borcea.RangeBridgeBoxes72
import Borcea.RangeBridgeBoxes68
import Borcea.SeventeenTenths60To89
import Borcea.RangeBridgeFixed57
import Borcea.RangeBridgeFixed53
import Borcea.RangeBridgeFixed50
import Borcea.RangeBridgeSums48
import Borcea.RangeBridgeSums46
import Borcea.RangeBridgeSums44
import Borcea.RangeBridgeGrid38
import Borcea.RangeBridgeFixed39
import Borcea.CentroidPanelBounds

namespace Borcea

theorem degreeBound_seventeenTenths_from90 {n : ℕ} (hn : 90 ≤ n) {p : ℝ}
    (hp : 17/10 ≤ p) : DegreeBound n p := by
  by_cases h : 100 ≤ n
  · exact degreeBound_seventeenTenths_from100 h hp
  · exact FiniteExclusions.RangeBridge.Band90To99.boxes90to99_bound hn (by omega) hp

theorem degreeBound_seventeenTenths_from68 {n : ℕ} (hn : 68 ≤ n) {p : ℝ}
    (hp : 17/10 ≤ p) : DegreeBound n p := by
  by_cases h90 : 90 ≤ n
  · exact degreeBound_seventeenTenths_from90 h90 hp
  by_cases h78 : 78 ≤ n
  · exact FiniteExclusions.RangeBridge.Band78To89.boxes78to89_bound h78 (by omega) hp
  by_cases h72 : 72 ≤ n
  · exact FiniteExclusions.RangeBridge.Band72To77.boxes72to77_bound h72 (by omega) hp
  · exact FiniteExclusions.RangeBridge.Band68To71.boxes68to71_bound hn (by omega) hp

/-- The finite atlas down to degree 57 joins the existing unbounded theorem. -/
theorem degreeBound_seventeenTenths_from57 {n : ℕ} (hn : 57 ≤ n) {p : ℝ}
    (hp : 17/10 ≤ p) : DegreeBound n p := by
  by_cases h90 : 90 ≤ n
  · exact degreeBound_seventeenTenths_from90 h90 hp
  by_cases h60 : 60 ≤ n
  · exact degreeBound_seventeenTenths_60_to_89 h60 (by omega) hp
  · exact FiniteExclusions.RangeBridge.FixedBand57To59.boxes57to59_bound hn (by omega) hp

theorem degreeBound_seventeenTenths_from50 {n : ℕ} (hn : 50 ≤ n) {p : ℝ}
    (hp : 17/10 ≤ p) : DegreeBound n p := by
  by_cases h57 : 57 ≤ n
  · exact degreeBound_seventeenTenths_from57 h57 hp
  by_cases h53 : 53 ≤ n
  · exact FiniteExclusions.RangeBridge.FixedBand53To56.boxes53to56_bound h53 (by omega) hp
  · exact FiniteExclusions.RangeBridge.FixedBand50To52.boxes50to52_bound hn (by omega) hp

theorem degreeBound_seventeenTenths_from44 {n : ℕ} (hn : 44 ≤ n) {p : ℝ}
    (hp : 17/10 ≤ p) : DegreeBound n p := by
  by_cases h50 : 50 ≤ n
  · exact degreeBound_seventeenTenths_from50 h50 hp
  by_cases h48 : 48 ≤ n
  · exact FiniteExclusions.RangeBridge.SumBand48To49.boxes48to49_bound h48 (by omega) hp
  by_cases h46 : 46 ≤ n
  · exact FiniteExclusions.RangeBridge.SumBand46To47.boxes46to47_bound h46 (by omega) hp
  · exact FiniteExclusions.RangeBridge.SumBand44To45.boxes44to45_bound hn (by omega) hp

theorem degreeBound_thirtyEight_seventeenTenths {p : ℝ} (hp : 17/10 ≤ p) : DegreeBound 38 p :=
  FiniteExclusions.RangeBridge.GridBand38To38.boxes38to38_bound le_rfl le_rfl hp

theorem degreeBound_seventeenTenths_from38 {n : ℕ} (hn : 38 ≤ n) {p : ℝ}
    (hp : 17/10 ≤ p) : DegreeBound n p := by
  by_cases h44 : 44 ≤ n
  · exact degreeBound_seventeenTenths_from44 h44 hp
  by_cases h40 : 40 ≤ n
  · exact FiniteExclusions.Panel.degrees40to59_bound h40 (by omega) hp
  rcases (show n = 38 ∨ n = 39 by omega) with rfl | rfl
  · exact degreeBound_thirtyEight_seventeenTenths hp
  · exact FiniteExclusions.RangeBridge.FixedBand39To39.boxes39to39_bound le_rfl le_rfl hp

end Borcea
