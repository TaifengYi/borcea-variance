import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "296751179 261099595 261099659 422580363 261099659 424677579 4292 s m a 261099659 r s m a"

theorem tile266 : Covered ⟨⟨(5/4),(45/32)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),(13/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
