import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "300945451 262148139 307237131 307237131 307237131 r s m a 262148139 r"

theorem tile150 : Covered ⟨⟨(45/32),(25/16)⟩,⟨(3/4),(7/8)⟩,⟨(5/8),(11/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
