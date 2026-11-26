import Borcea.MiddlePanels24.Arithmetic0
import Borcea.MiddlePanels24.Coverage0
namespace Borcea.LowDegreeCover.MiddlePanels.Degree24.Stage0
open FiniteExclusions FiniteCells UniformBoxes FastCover
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem verified : SlabExcludes 23 U₀ (0/65536) (2048/65536) :=
  stage.excludes U₀ ordinaryRows logRows (by decide +kernel) geometryOK numericOK

end Borcea.LowDegreeCover.MiddlePanels.Degree24.Stage0
