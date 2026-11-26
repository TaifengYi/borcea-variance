import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4164 4175 a 296751179 296751243 4239 s m 4175 a r"

theorem tile267 : Covered ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(7/8)⟩,⟨(13/16),(7/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
