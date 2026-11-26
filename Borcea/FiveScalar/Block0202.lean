import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4164 4164 4164 a r 4164 s 4964 4964 4964 a r 4964 s m 4164 a 4165 4164 4165 r s 4965 4964 4965 r s m 4165 a r 4164 4164 4164 a r s 4260 4260 4260 a r 4260 s 4996 4996 4996 a r 4996 s m 4260 a 4261 4260 4261 r s 4997 4996 4997 r s m 4261 a r 4260 4260 4260 a r s m 4164 4165 r 4164 s 4260 4261 r 4260 s"
  "m a 4165 r 4164 4165 4164 s 4261 4260 s m 4164 a r s 4228 4228 4228 a r 4228 s 5028 5028 5028 a r 5028 s m 4228 a 4229 4228 4229 r s 5029 5028 5029 r s m 4229 a r 4228 4228 4228 a r s 4292 4292 a 4293 4292 4293 r s 5061 5060 s m 4293 a r 4292 4292 4292 a r s m 4228 4229 r 4228 s 4292 4293 r 4292 s"
  "m a 4229 r 4228 4229 4228 s 4293 4292 s m 4228 a r s m 4164 4164 a 4165 r 4164 s 4228 4228 a 4229 r 4228 s m a 4165 r"

theorem tile202 : Covered ⟨⟨(55/32),(15/8)⟩,⟨(3/4),(7/8)⟩,⟨(11/16),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
