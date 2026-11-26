import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "1211185029131 1340159897603 4272132 s m 1159645421579 1314264264715 1322854199307 5111015362571 4280324 s m 1314264264715 5093835493387 5102425427979 5136785285131 4399108 s m 5093835493387 5128195350539 6064498221067 6408095637515 4431876 s m 5128195350539 6459635245072 6459635245072 s m a 4399108 5128195350539 6459635245067 6459635245072 s m a r s m a 4280324 5093835493387 5128195350539 4399108 4399108 a 4399108 r s m a r s m a 4272132 1314264264715 5093835493387 4280324 4280324 a 4280324 r s m a r s m a"

theorem tile84 : DegreeCovered 5 ⟨⟨(25/32),(15/16)⟩,⟨(15/16),1⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
