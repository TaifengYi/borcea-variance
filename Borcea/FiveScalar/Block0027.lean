import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "115450211 114299243 124785035 125833611 130126435 130028144 130028139 r s m 124785035 128979563 132125296 128979568 a 128979563 r s m a 125833611 124785035 a r s m a 115450211 114299243 124785035 124785035 124785035 r s m a r"

theorem tile27 : Covered ⟨⟨(55/64),(15/16)⟩,⟨(7/8),(15/16)⟩,⟨(15/16),(31/32)⟩,⟨(7/8),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
