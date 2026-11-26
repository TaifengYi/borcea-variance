import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4143"

theorem tile301 : Covered ⟨⟨(45/32),(25/16)⟩,⟨(3/4),(7/8)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
