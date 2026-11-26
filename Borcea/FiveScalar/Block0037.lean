import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "38801451 37752875 45093099 45093099 4321 r s m a"

theorem tile37 : Covered ⟨⟨(15/16),(5/4)⟩,⟨(7/8),1⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
