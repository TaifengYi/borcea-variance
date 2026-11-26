import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "403731124235 395141189643 644249346059 644249346059 4251649 r s m a"

theorem tile102 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(7/8),1⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
