import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "43795353639 44064837671 a 43795353639 44064837671 a r 43795353639 4132 a 43795353639 44064837671 a r s 368054535 43795353863 44064837895 a r 368054535 43795353863 44064837895 a r s m 44334321703 44603805735 a 44334321703 44603805735 a r 4132 44334321703 4132 a r s 369103111 44334321927 44603805959 a r 4356 4356 4356 a r s m a"

theorem tile121 : Covered ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(11/16)⟩,⟨(5/8),(11/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
