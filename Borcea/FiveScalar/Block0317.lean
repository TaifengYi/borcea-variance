import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4452 4452 a 37071884647 83779653991 4452 a r 4452 s 37071884871 83779654215 4676 a r 4676 s m 4452 a r 4452 s 4484 4484 a 4484 83779654023 4484 a r 4484 s 4708 83779654247 4708 a r 4708 s m 4484 a r 4484 s m 4452 4452 4452 a r 4452 s 4484 m a"

theorem tile317 : Covered ⟨⟨(95/64),(25/16)⟩,⟨(3/4),(25/32)⟩,⟨(3/4),(25/32)⟩,⟨(7/8),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
