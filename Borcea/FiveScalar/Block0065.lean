import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "24189079623 24458563655 a 24189079623 24458563655 a r 4164 4164 a 24189079623 24458563655 a r s 24189079687 24458563719 a 24189079687 24458563719 a r 4228 4228 a 24189079687 24458563719 a r s m 23650111559 4164 a 23650111559 23919595591 a r 4164 4164 4164 a r s 23650111623 4228 a 23650111623 23919595655 a r 4228 4228 4228 a r s m a"

theorem tile65 : Covered ⟨⟨(45/32),(25/16)⟩,⟨(5/8),(11/16)⟩,⟨(11/16),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
