import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "24189079559 24458563591 a 24189079559 24458563591 a r 4100 4100 a 24189079559 24458563591 a r s 24189079655 24458563687 a 24189079655 24458563687 a r 4196 4196 a 24189079655 24458563687 a r s m 23650111495 4100 a 23650111495 23919595527 a r 4100 4100 4100 a r s 23650111591 4196 a 23650111591 23919595623 a r 4196 4196 4196 a r s m a"

theorem tile61 : Covered ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(11/16)⟩,⟨(11/16),(3/4)⟩,⟨0,(1/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
