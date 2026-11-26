import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4198404 8839046893575 4198404 a r 4198404 s 4251652 8856226816007 4251652 a r 4251652 s m 4198404 a"

theorem tile171 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
