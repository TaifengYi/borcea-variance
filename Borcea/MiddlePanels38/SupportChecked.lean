import Borcea.MiddlePanels38.SupportData

namespace Borcea.LowDegreeCover.MiddlePanels.Degree38
open FiniteExclusions FiniteCells UniformBoxes FastCover
set_option maxRecDepth 200000
set_option maxHeartbeats 0

def ordinaryRows : RowBank := ordBank ordinary (by decide +kernel) (by decide +kernel)
def logRows : ℕ→LogRow := logBank logs (by decide +kernel) (by decide +kernel)

end Borcea.LowDegreeCover.MiddlePanels.Degree38
