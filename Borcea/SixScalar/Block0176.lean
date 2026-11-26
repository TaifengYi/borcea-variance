import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "8856226816007 8907766423559 8856226816007 a r 4251652 8907766423559 4251652 a r s 8916356378631 8924946313223 8916356378631 a r 4272132 8924946313223 4272132 a r s m 4251652 4251652 a 8933536227335 4251652 a r 4251652 s 4272132 8950716116999 4272132 a r 4272132 s m a"

theorem tile176 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
