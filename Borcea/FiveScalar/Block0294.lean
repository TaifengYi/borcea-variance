import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4132 40026771499 4132 s 40026773035 5668 s m 4132 a r 4132 s 4388 4388 40026771755 r 4388 s 4580 40026771947 r 4580 s m 4388 a r 4388 s m 4132 a 40026771499 4132 s 40026773035 5668 s m 4132 a 109819990059 40841515051 a r 4132 s 40026771755 4388 s 40026771947 4580 s m 4388 a 109819990315 40841515307 a r 4388 s m 4132 300945451 r 4143 s 4388 4388 4388 a r 4399 s m a r"

theorem tile294 : Covered ⟨⟨(45/32),(95/64)⟩,⟨(3/4),(13/16)⟩,⟨(25/32),(13/16)⟩,⟨(1/2),(5/8)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
