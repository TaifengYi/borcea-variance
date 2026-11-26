import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "265293863 273682471 265293863 a r 4132 s 274731239 275779815 4324 a r 4324 s m 4132 4132 4132 a r 4132 s 4324 4324 4324 a r 4324 s m a"

theorem tile120 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
