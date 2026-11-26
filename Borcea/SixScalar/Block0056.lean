import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "652839280647 919127252999 652839280647 a r 4251652 s 927717208071 936307142663 927717208071 a r 4272132 s m 4251652 893357449223 4251652 a r 4251652 s 4272132 910537338887 4272132 a r 4272132 s m a"

theorem tile56 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(11/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
