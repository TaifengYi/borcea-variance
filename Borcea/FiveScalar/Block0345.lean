import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4132 4132 a 4132 4132 a 4132 4132 a 4133 r 4132 s 4356 4356 a 4357 r 4356 s m 4132 4133 r 4132 s 4356 4357 r 4356 s m a r 4132 s 4324 4324 a 4324 4324 a 4325 r 4324 s 4452 4452 a 4453 r 4452 s m 4324 4325 r 4324 s 4452 4453 r 4452 s m a r 4324 s m 4132 4132 4132 a r 4132 s 4324 4324 4321 a r 4324 s m"
  "a r"

theorem tile345 : Covered ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
