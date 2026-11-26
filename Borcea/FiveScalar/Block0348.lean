import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4100 4097 a 4100 4101 r 4111 s 4164 4165 r 4175 s m 4100 a 4101 r 4111 s 4132 4132 a 4133 r 4143 s m 4097 a r"

theorem tile348 : Covered ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
