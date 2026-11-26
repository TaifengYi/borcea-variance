import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4452 4452 a 4452 4452 a 4453 r 4452 4453 r s 4484 4484 a 4485 r 4484 s m 4453 4452 s 4485 4484 s m a r"

theorem tile247 : Covered ⟨⟨(105/64),(55/32)⟩,⟨(3/4),(13/16)⟩,⟨(23/32),(3/4)⟩,⟨(7/8),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
