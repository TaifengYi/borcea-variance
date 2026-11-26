import Borcea.MiddlePanels38.Proof0
import Borcea.MiddlePanels38.Proof1
import Borcea.MiddlePanels38.Proof2
import Borcea.MiddlePanels38.Proof3
import Borcea.MiddlePanels38.Proof4
import Borcea.MiddlePanels38.Proof5
import Borcea.MiddleVarianceScanData

namespace Borcea.LowDegreeCover.MiddlePanels.Degree38
open FiniteExclusions FiniteCells UniformBoxes FastCover
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem degreeBound {p : ℝ} (hp : 17/10≤p) : DegreeBound 38 p := by
  apply degreeBound_of_slabs 37 (by decide) (by decide) U₀ _
    Stage0.verified Stage1.verified Stage2.verified Stage3.verified Stage4.verified Stage5.verified hp
  intro z hz hv
  norm_num only [Nat.cast_ofNat,show (37:ℝ)+1=38 by norm_num]
  exact (VarianceScan.variance_cap_38 z hz hv).trans (by norm_num [U₀])

end Borcea.LowDegreeCover.MiddlePanels.Degree38
