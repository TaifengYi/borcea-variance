import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "1211298275331 1159645421579 a 1159645421579 r"

theorem tile82 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(7/8),1⟩,⟨(7/8),(15/16)⟩,⟨(3/4),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
