import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4100 4100 a 4100 4100 a 4100 4100 a 4101 4100 4101 r s 4549 4548 4549 r s m 4101 a r 4100 4100 4100 a r s 4196 4196 a 4197 4196 4197 r s 4517 4516 4517 r s m 4197 a r 4196 4196 4196 a r s m 4100 4101 r 4100 s 4196 4197 r 4196 s m a r 4100 s 4164 4164 a 4164 4164 a 4165 4164 4165 r s 4261 4260 4261 r s m"
  "4165 a r 4164 4164 4164 a r s 4228 4228 a 4229 4228 4229 r s 4293 4292 4293 r s m 4229 a r 4228 4228 4228 a r s m 4164 4165 r 4164 s 4228 4229 r 4228 s m a r 4164 s m 4100 4100 4100 a r 4100 s 4164 4164 4164 a r 4164 s m a r"

theorem tile340 : Covered ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
