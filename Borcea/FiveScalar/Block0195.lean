import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4228 4228 4228 4228 a r 4228 s 5028 5028 5028 a r 5028 s m 4228 a r 4228 s 4292 4292 4292 4292 a r 4292 s 5060 m 4292 a r 4292 s m 4228 a 45139628171 4228 45139628171 r s 45139628971 5028 45139628971 r s m 45947031691 4229 r 4228 s 45947032491 5029 r 5028 s m a 4229 r 4228 4228 a 467669131 467669931 5028 s m 4229 a r s 45139628235 4292 45139628235 r s 45139629003 45139629003 r 5060"
  "45139629003 r s m 4292 4293 r 4292 s 5060 5061 r 5060 s m a 4293 r 4292 4292 a 4293 4292 s 5061 5060 s m 4292 a r s m 4228 4229 r 4228 s 5028 5029 r 5028 s m 4228 a 4229 r 4228 4229 r s 4292 4292 a 4293 r 4292 s m a r"

theorem tile195 : Covered ⟨⟨(105/64),(55/32)⟩,⟨(3/4),(13/16)⟩,⟨(23/32),(3/4)⟩,⟨(3/8),(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
