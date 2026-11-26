import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "652839280651 644249346059 901947404299 901947404334 s m a"

theorem tile91 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),(13/16)⟩,⟨(3/4),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
