import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "265293863 273682471 265293863 a r 265293863 273682471 265293863 a r s 274731239 275779815 274731239 a r 274731239 275779815 274731239 a r s m 264245287 276828199 264245287 a r 264245287 276828199 264245287 a r s 277876967 278925543 277876967 a r 277876967 278925543 277876967 a r s m a"

theorem tile113 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
