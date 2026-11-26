import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "21763723303 22033207335 a 4133 r 21763723303 22033207335 a 4133 123500761127 4133 r s 4389 m 4133 a r s 21763723527 22033207559 a 4357 r 21763723527 4356 a 4357 r s m 124036583463 4129 a 4133 r 4132 4129 a 4133 r s 4353 m a 4133 r 4132 4132 4133 r 4132 s 4388 m 4132 a r 4132 s 4356 4356 4356 a r 4356 s m 4132 4133 r 4132 s 4353 m a 4133 r s 21763723495 4321 a 4325 r 21763723495"
  "4321 a 4325 r s 4449 m 4321 a 4325 r 4324 4324 4321 a r 4324 s 4449 m 4321 a 4325 r s m"

theorem tile344 : Covered ⟨⟨(65/32),(35/16)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
