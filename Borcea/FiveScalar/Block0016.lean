import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "66154531 40898603 40898603 s 68247811 69300483 68161799 a 68161803 r s m a 66154531 40898603 a r 66064427 70258731 66064427 a 66064427 r s 71409923 72356099 71307527 a 72356099 71307531 109166915 109056327 109056331 r s m a r s m 67113003 4132 a 40898603 r 4132 67113003 4132 a r s 69210375 4356 a 69210379 68161803 110104907 4420 s m a r 4356 69210379 4356 s 4420 111153483 r 4420 s m 4356 a r s m a 66064427 71409923 71307531 71307531 r s m"
  "40898603 40898603 s 68161803 68161803 r 69210379 111153483 111153483 s m 68161803 110104907 4420 s m a 69210379 68161803 a r s m a r s"

theorem tile16 : Covered ⟨⟨(25/32),(15/16)⟩,⟨(3/4),(7/8)⟩,⟨(7/8),1⟩,⟨(1/2),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
