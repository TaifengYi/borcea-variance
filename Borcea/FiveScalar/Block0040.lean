import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "88084715 92279147 174068075 92279147 a 92279147 r s m 77598955 90181995 91230571 4452 a 90181995 r s m a 77598955 r"

theorem tile40 : Covered ⟨⟨(15/16),(35/32)⟩,⟨(7/8),1⟩,⟨(7/8),(15/16)⟩,⟨(3/4),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
