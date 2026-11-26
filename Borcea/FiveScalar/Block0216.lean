import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "368054539"

theorem tile216 : Covered ⟨⟨(25/16),(105/64)⟩,⟨(25/32),(13/16)⟩,⟨(11/16),(23/32)⟩,⟨(5/8),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
