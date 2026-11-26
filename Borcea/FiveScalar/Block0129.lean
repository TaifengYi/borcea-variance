import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4132 4132 a 48365047847 48634531879 a r 4132 s 389026055 48365048071 4356 a r 4356 s m 4132 4132 4132 a r 4132 s 4356 4356 4356 a r 4356 s m a"

theorem tile129 : Covered ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(11/16)⟩,⟨(5/8),(11/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
