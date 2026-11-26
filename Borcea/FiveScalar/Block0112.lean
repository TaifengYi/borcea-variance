import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4164 4164 4164 4164 a r 4164 s 4228 4228 4228 a r 4228 s m 4164 a r"

theorem tile112 : Covered ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
