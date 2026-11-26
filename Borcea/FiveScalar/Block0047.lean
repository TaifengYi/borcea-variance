import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "37752875 37752875 r 4143 s 55578859 58724715 4463 s m 4335 a 45093099 r 4335 s m"

theorem tile47 : Covered ⟨⟨(35/32),(5/4)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
