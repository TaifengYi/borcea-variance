import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "652839280686 652839280686 s 936307142702 927717208110 a 927717208075 r 927717208206 927717208075 r s m 644249346094 644249346094 s 910537338926 901947404334 a 901947404299 r 901947404334 s m a"

theorem tile101 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(13/16),(7/8)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
