import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "38801451 76550187 84939019 84939019 84939019 r s m 38801451 78647563 78647563 s m a 38801451 r s"

theorem tile39 : Covered ⟨⟨(15/16),(35/32)⟩,⟨(7/8),1⟩,⟨(7/8),1⟩,⟨(1/2),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
