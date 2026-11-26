import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "261099527 296751111 261099527 a r 261099527 296751111 261099527 a r s 261099591 296751175 261099591 a r 261099591 296751175 261099591 a r s m 260050951 270536711 260050951 a r 260050951 270536711 4100 a r s 260051015 270536775 260051015 a r 260051015 270536775 4164 a r s m a"

theorem tile57 : Covered ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
