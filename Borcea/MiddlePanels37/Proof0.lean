import Borcea.MiddlePanels37.Arithmetic0
import Borcea.MiddlePanels37.Coverage0
namespace Borcea.LowDegreeCover.MiddlePanels.Degree37.Stage0
open FiniteExclusions FiniteCells UniformBoxes FastCover
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem verified : SlabExcludes 36 U₀ (0/65536) (2048/65536) :=
  stage.excludes U₀ ordinaryRows logRows (by decide +kernel) geometryOK numericOK

end Borcea.LowDegreeCover.MiddlePanels.Degree37.Stage0
