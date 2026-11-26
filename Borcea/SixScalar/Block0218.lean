import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4194309 4194309 7945693691950 s 4206597 7945693704238 s m 4194309 a 4194305 r s 4198405 4198405 7971463499822 s 4251653 m 4198405 a 4198401 r s m 4194309 a"

theorem tile218 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
