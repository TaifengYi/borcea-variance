import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "43795353671 44064837703 a 43795353671 44064837703 a r 43795353671 4164 a 43795353671 44064837703 a r s 43795353735 44064837767 a 43795353735 44064837767 a r 43795353735 4228 a 43795353735 44064837767 a r s m 44334321735 44603805767 a 44334321735 44603805767 a r 4164 4164 a 44334321735 4164 a r s 44334321799 44603805831 a 44334321799 44603805831 a r 4228 4228 a 44334321799 4228 a r s m a"

theorem tile94 : Covered ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(11/16)⟩,⟨(5/8),(11/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
