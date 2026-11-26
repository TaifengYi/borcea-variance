import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "403731124231 618479489031 403731124231 a r 403731124231 618479489031 403731124231 a r s 627069476871 1752430600195 627069476871 a r 627069476871 1752350908423 627069476871 a r s m 635659358215 4198404 a 635659358215 395141189639 a r 4198404 635659358215 4198404 a r s 644249346055 652839280647 644249346055 a r 4251652 652839280647 4251652 a r s m a"

theorem tile37 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
