import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "259006467 260050951 259002375 a 260063235 260050951 261120003 260050951 a r s 262168611 m 259014659 259002375 263196679 259002375 a r s 264257571 264245287 265293863 264245287 a r s m a r s 266346499 4097 a 266346499 4097 a r 266342407 4097 a 266342407 267390983 266342407 a r 266342407 267390983 266342407 a r s 268439591 269488167 268439591 a r 268439591 269488167 268439591 a r s m 4097 a r s a"

theorem tile48 : Covered ⟨⟨(5/4),(5/2)⟩,⟨0,(1/2)⟩,⟨0,(1/2)⟩,⟨0,1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
