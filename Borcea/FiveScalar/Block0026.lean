import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "74453227 112201963 116396555 116396555 116396555 r s m 74453227 113250827 121639435 113250827 a 113250827 r s m a 74453227 r s"

theorem tile26 : Covered ⟨⟨(55/64),(15/16)⟩,⟨(7/8),(15/16)⟩,⟨(15/16),1⟩,⟨(3/4),(7/8)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
