import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4198404 4198404 a 4198404 4198404 a 1760940789767 4198404 a 1760940789806 618479489070 a r 4198404 s 1778120716295 4255748 a 1778120716334 4255748 s 1958509350919 m 1769530781703 a r 4255748 s m 4198404 a r 4198404 s 4251652 4251652 a 1752350908423 2216207376391 1752350908423 a r 4251652 s 2276336939015 2267747004423 2276336939015 a r 4272132 s m 4251652 a r 4251652 s m 4198404 a r"

theorem tile60 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
