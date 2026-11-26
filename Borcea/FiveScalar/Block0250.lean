import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4325 4325 4325 4324 s 5861 5860 s m 4325 a 4325 r s 5829 5829 5828 s 5893 5892 s m 5828 a 5829 r s m 4325 a 4325 r 4324 4325 r 4324 s 5828 5829 r 5828 s m 4324 a 4325 r s 4613 4613 4612 s 75208595271 m 4612 a 4613 r s 4645 75208593959 4644 a 4645 r s m 4613 a 4613 r 4612 4613 r 4612 s 4644 4645 r 4644 s m 4612 a 4613"
  "r s m 4325 a 4325 r s 4453 4453 75208593767 4452 a 4453 r s 4677 m 4453 a 4453 r 4452 4453 r 4452 s 4676 4677 r 4676 s m 4452 a 4453 r s 4485 4484 4485 r 4484 s 4708 4709 r 4708 s m 4484 a 4485 r s m 4453 a 4453 r s m 4325 a 4325 r 4324 4325 r 4324 s 4612 4613 r 4612 s m 4324 a 4325 r 4324 4325 r s"
  "4452 4453 r 4452 s 4484 4485 r 4484 s m 4452 a 4453 r 4452 4453 r s m 4324 4325 r 4324 s 4453 4452 s m a 4325 r s"

theorem tile250 : Covered ⟨⟨(55/32),(15/8)⟩,⟨(3/4),(7/8)⟩,⟨(5/8),(3/4)⟩,⟨(3/4),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
