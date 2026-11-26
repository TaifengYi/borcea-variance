import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "73404643 112201959 4324 a 112201959 74453223 a r 4324 112201959 4324 a r s 114299239 115450211 114299239 a r 4452 115347815 4452 a r s m a"

theorem tile18 : Covered ⟨⟨(25/32),(15/16)⟩,⟨(3/4),(13/16)⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
