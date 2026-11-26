import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "273682475"

theorem tile211 : Covered ⟨⟨(25/16),(105/64)⟩,⟨(25/32),(13/16)⟩,⟨(11/16),(23/32)⟩,⟨(1/2),(5/8)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
