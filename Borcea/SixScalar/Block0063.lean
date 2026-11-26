import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "429614174211 1194005106691 429626757123 429500928011 429500928011 r s 1228364902403 m a 1194005106691 429500928046 a r s 1202595094531 m"

theorem tile63 : DegreeCovered 5 ⟨⟨(5/8),(25/32)⟩,⟨(3/4),(7/8)⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
