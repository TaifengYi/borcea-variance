import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4356 4356 40026771723 r 4356 s 4804 40026772171 r 4804 s m 4356 a r 4356 s 4420 4420 40026771787 r 4420 s 5700 40026773067 r 5700 s m 4420 a r 4420 s m 4356 a 40026771723 40026771723 r 4356 s 40026772171 40026772171 r 4804 s m 4356 a 109819990283 4356 s 109819990731 4804 s m 40841515275 4356 s 40841515723 4804 s m a r 4356 s 40026771787 40026771787 r 4420 s 40026773067 40026773067 r 5700 s m 4420 a 609227083 4420 s 40026773067"
  "610276939 r 5700 s m 40841515339 4420 s 40841516619 5700 s m a r 4420 s m 4356 4356 4356 a r 4367 s 4420 4420 4420 a r 4431 s m a r"

theorem tile297 : Covered ⟨⟨(45/32),(95/64)⟩,⟨(3/4),(13/16)⟩,⟨(25/32),(13/16)⟩,⟨(5/8),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
