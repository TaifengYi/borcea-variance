import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "43795353607 44064837639 a 43795353607 44064837639 a r 43795353607 4100 a 43795353607 44064837639 a r s 43795353703 44064837735 a 43795353703 44064837735 a r 43795353703 4196 a 43795353703 44064837735 a r s m 44334321671 44603805703 a 44334321671 44603805703 a r 4100 4100 a 44334321671 4100 a r s 44334321767 44603805799 a 44334321767 44603805799 a r 4196 4196 a 44334321767 4196 a r s m a"

theorem tile89 : Covered ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(11/16)⟩,⟨(5/8),(11/16)⟩,⟨0,(1/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
