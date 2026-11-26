import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4324"

theorem tile316 : Covered ⟨⟨(95/64),(25/16)⟩,⟨(3/4),(13/16)⟩,⟨(25/32),(13/16)⟩,⟨(3/4),(7/8)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
