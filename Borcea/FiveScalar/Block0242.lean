import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "93993832811 4452 s 93993834379 6020 s m 4452 a 515903851 r 4452 4452 4452 a r s 4676 93993833035 r 4676 s 5988 93993834347 r 5988 s m 4676 a 516952651 r 4676 4676 4676 a r s m 4452 379588971 r 4452 s 4676 545264203 4676 a r 4676 s m a 4453 r 4452 4452 a 4452 4452 a 4453 r 4452 s 4676 4677 r 4676 s m 4452 a r s 4484 93993832843 r 4484 s 4740 546312843 r 4740 s"
  "m 4484 a 519049611 r 4484 4484 4484 a r s 4708 523244139 r 4708 s 4772 524292779 r 4772 s m 4708 a 523244139 520098411 525341355 4772 s m a r 4708 4708 4708 a r s m 4484 547361163 4740 m 4484 a r 4484 s 4708 4708 4708 a r 4708 s m a 4485 r 4484 4484 a 4484 4485 r 4484 s 4708 4709 r 4708 s m 4484 a r s m"

theorem tile242 : Covered ⟨⟨(205/128),(105/64)⟩,⟨(25/32),(13/16)⟩,⟨(23/32),(3/4)⟩,⟨(7/8),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
