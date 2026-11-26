import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4198404 4198404 a 8134672257031 1293330621140999 1302135304097799 a r 4198404 4198404 4198404 a r s 8143262248967 m 4198404 4198404 4198404 a r 4198404 s 4255748 4255748 4255748 a r 4255748 s m a r 4198404 4198404 4198404 a r s 4251652 4251652 a 8160442114055 8169032048647 a r 4251652 s m 4198404 4198404 4198404 a r 4198404 s 4251652 4251652 4251652 a r 4251652 s m a"

theorem tile159 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
