import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4198404 4198404 a 4198404 4198404 a 4198404 4198404 a 8272111210542 r 4198404 8272111210542 r s 4255748 4255748 a 4255749 r 4255748 s m 4198404 4198405 r 4198404 s 4255748 4255749 r 4255748 s m a r 4198404 s 4251652 4251652 a 4251652 4251652 a 4251653 r 4251652 s 4272132 4272132 a 4272133 r 4272132 s m 4251652 4251653 r 4251652 s 4272132 4272133 r 4272132 s m a r 4251652 s m 4198404 4198404 4198404 a r 4198404 s 4251652 4251652 4251652 a r 4251652"
  "s m a r"

theorem tile216 : DegreeCovered 5 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
