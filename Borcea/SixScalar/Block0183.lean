import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4194308 4194308 4194308 7876974215310 r 4194308 s 4202500 4202500 4202500 a r 4202500 s m 4194308 a r 4194308 s 4206596 4206596 4206596 4206596 a r 4206596 s 4210692 m 4206596 a r 4206596 s m 4194308 a r 4194319 s 4198404 4198404 4198404 4198404 a r 4198404 s 4251652 4251652 4251652 a r 4251652 s m 4198404 a r 4198415 s m"

theorem tile183 : DegreeCovered 5 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
