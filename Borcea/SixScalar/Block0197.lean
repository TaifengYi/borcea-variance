import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "8856226816046 8856226816046 s 8924946313262 8916356378670 a 8916356378670 r 8916356378670 s m 8847636881454 4251663 s 8942126182446 8942126182446 r 4272143 s m a"

theorem tile197 : DegreeCovered 5 ⟨⟨(5/4),(45/32)⟩,⟨(13/16),(7/8)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
