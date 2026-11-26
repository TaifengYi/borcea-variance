import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "275779815 43795353831 44064837863 a r 275779815 43795353831 44064837863 a r s 379588967 m 274731239 380637415 44603805927 a r 4324 4324 4324 a r s 381686119 382734695 381686119 a r 4452 4452 4452 a r s m a"

theorem tile125 : Covered ⟨⟨(25/16),(55/32)⟩,⟨(5/8),(11/16)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
