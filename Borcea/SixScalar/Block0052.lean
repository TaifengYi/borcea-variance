import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "652839280647 919127252999 652839280647 a r 652839280647 919127252999 652839280647 a r s 927717208071 936307142663 927717208071 a r 927717208071 936307142663 927717208071 a r s m 644249346055 893357449223 644249346055 a r 644249346055 893357449223 644249346055 a r s 901947404295 910537338887 901947404295 a r 901947404295 910537338887 901947404295 a r s m a"

theorem tile52 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
