import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4272132 4272132 4272132 a r"

theorem tile100 : DegreeCovered 5 ⟨⟨(75/64),(5/4)⟩,⟨(3/4),(13/16)⟩,⟨(27/32),(7/8)⟩,⟨(7/8),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
