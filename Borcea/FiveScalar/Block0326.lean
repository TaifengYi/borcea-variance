import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "295702571 295702571 s 298848491 299897067 4335 a 4321 r s m 4133 4143 s 4325 4335 s m a"

theorem tile326 : Covered ⟨⟨(5/4),(25/16)⟩,⟨(7/8),1⟩,⟨(3/4),(7/8)⟩,⟨(1/2),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
