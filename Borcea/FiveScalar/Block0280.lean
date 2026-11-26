import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "297799723 304091403 304091403 304091403 r s m 295702571 321916971 295702571 4132 s 324014379 4388 s m a 295702571 r s 305139979 314577163 314577163 s 325062987 325062987 s m 305139979 4356 s 315625803 4420 s m a 305139979 r s m a"

theorem tile280 : Covered ⟨⟨(5/4),(45/32)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),(13/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
