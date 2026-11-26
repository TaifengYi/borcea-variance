import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4132 4132 a 4132 4132 a 76550183 83890215 4132 a r 4132 s 84939015 85987591 4356 a r 4356 s m 4132 a r 4132 s 4324 4324 a 88084711 4324 a r 4324 s m 4132 a r"

theorem tile12 : Covered ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
