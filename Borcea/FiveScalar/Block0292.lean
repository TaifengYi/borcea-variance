import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4324 4335 a 4324 4324 a 299897067 r 4335 s 4452 4452 a 327160171 r 4463 s m 4335 a r"

theorem tile292 : Covered ⟨⟨(5/4),(45/32)⟩,⟨(3/4),(7/8)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
