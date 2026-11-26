import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4100 4100 a 48365047815 48634531847 a r 4100 4100 4100 a r s 4196 4196 a 48365047911 48634531943 a r 4196 4196 4196 a r s m 4100 4100 4100 a r 4100 s 4196 4196 4196 a r 4196 s m a"

theorem tile99 : Covered ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(11/16)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
