import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "429597396995 420990685187 1151151902723 420910993454 1176921763843 m a 420910993419 r s 1159741890563 m a 420910993419 r"

theorem tile62 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
