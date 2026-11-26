import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4324 4324 4324 a r 4324 s 4612 4612 4612 a r 4612 s m 4324 a 53163331815 4325 4324 s 5829 5828 s m a 4325 r 4324 4324 a 4325 r s 53163332103 4613 4612 s 4645 4644 s m a 4613 r 4612 4612 a 4613 r s m 4325 4324 4325 r s 4613 4612 4613 r s m a r 4324 4324 4324 a r s 4452 4452 4452 a r 4452 s 4484 4484 4484 a r 4484 s"
  "m 4452 a 53163331943 4453 4452 s 54006387271 m a 4453 r 4452 4453 r s 53163331975 412094855 a 4485 r 4484 4485 r s m 4453 4452 s 4485 4484 s m a r 4452 4452 4452 a r s m"

theorem tile137 : Covered ⟨⟨(115/64),(15/8)⟩,⟨(11/16),(3/4)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
