import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4194308 4194308 a 7945693691950 7945693704238 4206596 s m 4194308 a 4194309 r 4194319 s 7971463499822 4198404 s 4251652 m 4198404 a 4198405 r 4198415 s m 7911333954733 4198405 m a r"

theorem tile219 : DegreeCovered 5 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
