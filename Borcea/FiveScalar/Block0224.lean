import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4356 4356 4356 a r 4356 s 4420 m 4356 a 4356 4357 r 4356 s 4804 4805 r 4804 s m 4356 a 4357 r 4356 4357 r s 4420 4421 r 4420 s 5700 5701 r 5700 s m 4420 a 4421 r 4420 4421 r s m 4356 4357 r 4356 s 4420 4421 r 4420 s m a r"

theorem tile224 : Covered ⟨⟨(105/64),(55/32)⟩,⟨(3/4),(13/16)⟩,⟨(23/32),(3/4)⟩,⟨(5/8),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
