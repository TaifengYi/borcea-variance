import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "73494755 74539235 112292067 74453223 a 112292067 74453227 113250823 m a r s 114389347 m a 73494755 74539235 74453227 74453227 r s 114389347 m a r"

theorem tile17 : Covered ⟨⟨(25/32),(15/16)⟩,⟨(3/4),(7/8)⟩,⟨(7/8),(15/16)⟩,⟨(3/4),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
