import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "285216807 269488167 a 285216807 269488167 a r 4132 4132 a 285216807 4132 a r s 286265575 289411303 286265575 a r 4324 289411303 4324 a r s m 4132 4132 a 287313959 268439591 a r 4132 4132 4132 a r s 288362727 290459879 4321 a r 4324 4324 4321 a r s m a"

theorem tile341 : Covered ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
