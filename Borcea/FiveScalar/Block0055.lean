import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "260050951 4100 a 260050951 261099527 260050951 a r 260050951 261099527 260050951 a r s 262148135 295702567 262148135 a r 262148135 295702567 262148135 a r s m 259002375 263196679 259002375 a r 4100 4100 4100 a r s 264245287 265293863 264245287 a r 4132 4132 4132 a r s m a r 4100 4100 4100 4100 a r 4111 s 4132 4132 4132 a r 4143 s m 4100 a r s 4100 4097 a 266342407 267390983 4100 a r 4100 s 268439591 269488167 4132 a"
  "r 4132 s m 4097 a r 4100 s a"

theorem tile55 : Covered ⟨⟨(5/4),(5/2)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
