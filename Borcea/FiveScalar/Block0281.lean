import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4132 4143 a 297799723 4143 s 304091403 304091403 r 4367 s m 4143 a r"

theorem tile281 : Covered ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(7/8)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
