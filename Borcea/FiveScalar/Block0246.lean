import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4453 4453 4452 4452 a 4453 r s 4677 4676 4676 a 4677 r s m 4453 a 4453 r s 4485 4485 4484 4484 a 4485 r s 4709 4708 4708 a 4709 r s m 4485 a 4485 r s m 4453 a"

theorem tile246 : Covered ⟨⟨(105/64),(55/32)⟩,⟨(25/32),(13/16)⟩,⟨(11/16),(23/32)⟩,⟨(7/8),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
