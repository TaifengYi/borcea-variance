import Borcea.MiddlePanels38.Stage0
import Borcea.MiddlePanels38.SupportChecked

namespace Borcea.LowDegreeCover.MiddlePanels.Degree38.Stage0
open FiniteExclusions FiniteCells UniformBoxes FastCover
set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem verified : SlabExcludes 37 U₀ (0/65536) (2048/65536) :=
  stage.excludes U₀ ordinaryRows logRows (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Borcea.LowDegreeCover.MiddlePanels.Degree38.Stage0
