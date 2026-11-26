import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "271585287 263196679 a 271585287 263196679 a r 271585287 263196679 a 271585287 263196679 a r s 271585351 263196743 a 271585351 263196743 a r 271585351 263196743 a 271585351 263196743 a r s m 272633863 259002375 a 272633863 259002375 a r 272633863 4100 a 272633863 259002375 a r s 272633927 259002439 a 272633927 259002439 a r 272633927 4164 a 272633927 259002439 a r s m a"

theorem tile79 : Covered ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(5/8)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
