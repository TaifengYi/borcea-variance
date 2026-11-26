import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4100 4100 a 4101 r 4111 s 4164 4164 a 4165 r 4175 s m"

theorem tile329 : Covered ⟨⟨(55/32),(15/8)⟩,⟨(3/4),(7/8)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
