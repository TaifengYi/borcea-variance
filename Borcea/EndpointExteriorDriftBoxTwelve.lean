import Borcea.EndpointExteriorDriftBoxes

namespace Borcea.ExteriorDriftBoxes

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def twelveTree : Split :=
  (.mass 14 .leaf (.ratio 16 (.mass 21 (.ratio 13 .leaf (.mass 17 .leaf (.mass 19 .leaf .leaf))) .leaf) (.mass 21 .leaf (.mass 24 (.ratio 18 .leaf .leaf) .leaf))))

theorem twelve_passes : passes ⟨11,21,0,28,13⟩ twelveTree=true := by decide +kernel

end Borcea.ExteriorDriftBoxes
