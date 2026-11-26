import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4194308 4194308 a 4194308 4194308 a 455270727726 4194308 a r 4194308 s 4206596 4206596 a 455270740014 4206596 s 395983104000046 4210692 a 1357213876270 r 4210692 s m 4206596 a r 4206596 s m 4194308 a r"

theorem tile36 : DegreeCovered 5 ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(3/4)⟩,⟨(7/8),1⟩,⟨0,(1/2)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
