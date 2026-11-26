import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "35655691 35655691 r 39849995 39940163 39850059 s m 35655691 35655691 35655691 r s 63967307 35655755 a 35655755 r 63967307 35655755 35655819 4228 35655819 r s m a 35655755 r s m a 35655691 r s"

theorem tile13 : Covered ⟨⟨(5/8),(15/16)⟩,⟨(3/4),1⟩,⟨(3/4),1⟩,⟨0,(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
