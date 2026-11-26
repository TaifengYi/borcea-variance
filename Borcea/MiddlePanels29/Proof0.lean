import Borcea.MiddlePanels29.Arithmetic0
import Borcea.MiddlePanels29.Coverage0
namespace Borcea.LowDegreeCover.MiddlePanels.Degree29.Stage0
open FiniteExclusions FiniteCells UniformBoxes FastCover
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem verified : SlabExcludes 28 U₀ (0/65536) (2048/65536) :=
  stage.excludes U₀ ordinaryRows logRows (by decide +kernel) geometryOK numericOK

end Borcea.LowDegreeCover.MiddlePanels.Degree29.Stage0
