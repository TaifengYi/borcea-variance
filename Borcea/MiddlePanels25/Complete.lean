import Borcea.MiddlePanels25.Remaining
import Borcea.MiddleVarianceScanData

namespace Borcea.LowDegreeCover.MiddlePanels.Degree25
open FiniteExclusions FiniteCells UniformBoxes FastCover
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem degreeBound {p : ℝ} (hp : 17/10≤p) : DegreeBound 25 p := by
  apply degreeBound_of_slabs 24 (by decide) (by decide) U₀ _
    (by simpa only [show (0:ℚ)/65536=0 by norm_num, show (2048:ℚ)/65536=1/32 by norm_num] using Stage0.verified) (by simpa only [show (32768:ℚ)/65536=1/2 by norm_num, show (65536:ℚ)/65536=1 by norm_num] using Stage1.verified) (by simpa only [show (16384:ℚ)/65536=1/4 by norm_num, show (32768:ℚ)/65536=1/2 by norm_num] using Stage2.verified) (by simpa only [show (8192:ℚ)/65536=1/8 by norm_num, show (16384:ℚ)/65536=1/4 by norm_num] using Stage3.verified) (by simpa only [show (4096:ℚ)/65536=1/16 by norm_num, show (8192:ℚ)/65536=1/8 by norm_num] using Stage4.verified) (by simpa only [show (2048:ℚ)/65536=1/32 by norm_num, show (4096:ℚ)/65536=1/16 by norm_num] using Stage5.verified) hp
  intro z hz hv
  norm_num only [Nat.cast_ofNat,show (24:ℝ)+1=25 by norm_num]
  exact (VarianceScan.variance_cap_25 z hz hv).trans (by norm_num [U₀])

end Borcea.LowDegreeCover.MiddlePanels.Degree25
