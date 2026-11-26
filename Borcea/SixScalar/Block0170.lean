import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4194319"

theorem tile170 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(3/4)⟩,⟨(7/8),1⟩,⟨0,(1/2)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
