import Borcea.SeventeenTenthsFrom300
import Borcea.SeventeenFiniteClosureBounds
import Borcea.SeventeenTenths180To290
import Borcea.SeventeenFiniteClosure179
import Borcea.SeventeenFineBounds
import Borcea.RangeBridgeBoxes110
import Borcea.RangeBridgeBoxes118
import Borcea.SeventeenMesh100
import Borcea.SeventeenMesh105

namespace Borcea

theorem degreeBound_seventeenTenths_from291 {n : ℕ} (hn : 291≤n) {p : ℝ} (hp : 17/10≤p) :
    DegreeBound n p := by
  by_cases h : 300≤n
  · exact degreeBound_seventeenTenths_from300 h hp
  · exact FiniteExclusions.CentroidCover.degrees291to299_bound hn (by omega) hp

theorem degreeBound_seventeenTenths_from179 {n : ℕ} (hn : 179≤n) {p : ℝ} (hp : 17/10≤p) :
    DegreeBound n p := by
  by_cases h : 291≤n
  · exact degreeBound_seventeenTenths_from291 h hp
  by_cases h180 : 180≤n
  · exact degreeBound_seventeenTenths_180_to_290 h180 (by omega) hp
  have : n=179 := by omega
  subst n
  exact FiniteExclusions.CentroidCover.degree179_bound hp

theorem degreeBound_seventeenTenths_from161 {n : ℕ} (hn : 161≤n) {p : ℝ} (hp : 17/10≤p) :
    DegreeBound n p := by
  by_cases h : 179≤n
  · exact degreeBound_seventeenTenths_from179 h hp
  · exact FiniteExclusions.SharpLog.fine161to179_bound hn (by omega) hp

theorem degreeBound_seventeenTenths_from125 {n : ℕ} (hn : 125≤n) {p : ℝ} (hp : 17/10≤p) :
    DegreeBound n p := by
  by_cases h : 179≤n
  · exact degreeBound_seventeenTenths_from179 h hp
  · exact FiniteExclusions.SharpLog.degrees125to179_bound hn (by omega) hp

theorem degreeBound_seventeenTenths_from110 {n : ℕ} (hn : 110≤n) {p : ℝ} (hp : 17/10≤p) :
    DegreeBound n p := by
  by_cases h : 125≤n
  · exact degreeBound_seventeenTenths_from125 h hp
  by_cases h' : 118≤n
  · exact FiniteExclusions.RangeBridge.Band118To124.boxes118to124_bound h' (by omega) hp
  · exact FiniteExclusions.RangeBridge.Band110To117.boxes110to117_bound hn (by omega) hp

theorem degreeBound_seventeenTenths_from100 {n : ℕ} (hn : 100≤n) {p : ℝ} (hp : 17/10≤p) :
    DegreeBound n p := by
  by_cases h : 110≤n
  · exact degreeBound_seventeenTenths_from110 h hp
  by_cases h' : 105≤n
  · exact FiniteExclusions.SharpLog.mesh105to109_bound h' (by omega) hp
  · exact FiniteExclusions.SharpLog.mesh100to104_bound hn (by omega) hp

end Borcea
