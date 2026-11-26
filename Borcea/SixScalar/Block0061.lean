import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "412417523715 377961316363 377961328651 377961328686 377961328651 r s m a 377961316363 r 412321054766 412321067019 412321067054 412321067019 r s m 377961316398 1056566161419 377961328686 a 377961328651 r 1056566161419 1073746034699 1073746034734 s m 377961328782 a 377961328686 r s m a 377961316363 r s"

theorem tile61 : DegreeCovered 5 ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
