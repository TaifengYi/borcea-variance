import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4324 4324 4324 4324 a r 4324 s 4452 m 4324 a r"

theorem tile138 : Covered ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(11/16),(3/4)⟩,⟨(3/4),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
