import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4100 4100 4100 4100 a r 4111 s 4164 4164 4164 a r 4175 s m 4100 a r 4111 s 4132 4132 4132 4132 a r 4143 s 4324 4324 4324 a r 4335 s m 4132 a r 4143 s m"

theorem tile262 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
