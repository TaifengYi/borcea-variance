import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4132 4132 4132 a r 4132 s 4388 4388 4388 a r 4388 s m 4132 a 45139628075 45139628075 r 4132 45139628075 r s 45139629611 483399211 r 5668 s m 4132 4133 r 4132 s 5668 5669 r 5668 s m a 4133 r 4132 4133 4132 s 5669 5668 s m 4132 a r s 45139628331 4389 r 4388 s 4580 4581 r 4580 s m 4388 4389 r 4388 s 4580 m a 4389 r 4388 4389 4388 s 4580 m 4388 a"
  "r s m 4132 4132 a 4133 r 4132 s 4388 4388 a 4389 r 4388 s m a r"

theorem tile222 : Covered ⟨⟨(105/64),(55/32)⟩,⟨(3/4),(13/16)⟩,⟨(23/32),(3/4)⟩,⟨(1/2),(5/8)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
