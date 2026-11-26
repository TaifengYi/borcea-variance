import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4100 4100 a 4100 4100 a 75501579 4100 s 75501675 4196 s m 4100 a r 4100 s 4164 4164 a 4164 4164 a 75501643 r 4164 s 4228 4228 a 3765964935 4228 a r 4228 s m 4164 a r 4164 s m 4100 a r"

theorem tile8 : Covered ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(7/8),1⟩,⟨0,(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
