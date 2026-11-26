import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4194308 4194308 a 4194308 4194308 a 1988496847798279 4194308 a r 4194308 s 4202500 4202500 a 1988496847806471 4202500 a r 4202500 s m 4194308 a r 4194308 s 4206596 4206596 a 4206596 4206596 a 1988496847810567 4206596 a r 4206596 s 4210692 1988496847814663 4210692 a r 4210692 s m 4206596 a r 4206596 s m 4194308 a"

theorem tile165 : DegreeCovered 5 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
