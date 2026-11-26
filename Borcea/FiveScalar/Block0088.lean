import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4100 4100 a 271585287 263196679 a r 4100 4100 4100 a r s 4164 4164 a 271585351 263196743 a r 4164 4164 4164 a r s m 4100 4100 4100 a r 4100 s 4164 4164 4164 a r 4164 s m a"

theorem tile88 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
