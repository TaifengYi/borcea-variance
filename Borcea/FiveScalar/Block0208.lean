import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4133"

theorem tile208 : Covered ⟨⟨(25/16),(55/32)⟩,⟨(13/16),(7/8)⟩,⟨(5/8),(11/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
