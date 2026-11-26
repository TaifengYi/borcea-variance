import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "300945447 24189079591 24458563623 a r 300945447 24189079591 24458563623 a r s 306188551 24189079815 24458563847 a r 306188551 24189079815 4356 a r s m 262148135 23650111527 23919595559 a r 4132 4132 4132 a r s 307237127 23650111751 23919595783 a r 4356 s m a"

theorem tile74 : Covered ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(11/16)⟩,⟨(11/16),(3/4)⟩,⟨(1/2),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
