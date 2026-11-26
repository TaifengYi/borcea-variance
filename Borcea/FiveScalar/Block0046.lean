import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "77598955 77598955 s 90181995 90181995 r 91230571 4463 s 4484 177213835 r 4495 s m 4463 a 91230571 177213835 4495 s m 4463 a r s m"

theorem tile46 : Covered ⟨⟨(65/64),(35/32)⟩,⟨(15/16),1⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
