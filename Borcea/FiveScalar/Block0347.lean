import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4101 4101 4101 4100 s 4197 4196 s m 4100 a 4101 r s 4165 4165 4164 s 4229 4228 s m 4164 a 4165 r s m 4101 a 4097 r s 4133 m 4097 a"

theorem tile347 : Covered ⟨⟨(15/8),(5/2)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
