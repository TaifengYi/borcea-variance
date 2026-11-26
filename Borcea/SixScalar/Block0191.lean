import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "8924946313262 8924946313262 s 9277133639726 9294313508910 9277133639726 a 9277133639726 r s m 8916356378670 8916356378670 s 9285723574318 10222026444846 9285723574318 a 9285723574318 r s m a"

theorem tile191 : DegreeCovered 5 ⟨⟨(5/4),(85/64)⟩,⟨(25/32),(13/16)⟩,⟨(25/32),(13/16)⟩,⟨(7/8),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
