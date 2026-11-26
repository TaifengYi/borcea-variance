import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "38801447 76615715 38801447 a r 38801447 76550183 38801447 a r s 77598951 m 37752871 44044327 37752871 a r 4132 s 45093095 m a"

theorem tile9 : Covered ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
