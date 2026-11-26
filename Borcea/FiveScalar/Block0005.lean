import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "36704263 75501575 36704263 a r 36704263 75501575 36704263 a r s 36704327 75501639 36704327 a r 36704327 75501639 36704327 a r s m 33558535 42995719 33558535 a r 4100 s 33558599 42995783 33558599 a r 4164 s m a"

theorem tile5 : Covered ⟨⟨(15/16),(5/4)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
