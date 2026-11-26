import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "373297195 4389 375394603 4389 r s m 4133 a"

theorem tile221 : Covered ⟨⟨(105/64),(55/32)⟩,⟨(25/32),(13/16)⟩,⟨(11/16),(23/32)⟩,⟨(1/2),(5/8)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
