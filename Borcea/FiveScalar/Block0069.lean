import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "295702567 297799719 295702567 a r 295702567 297799719 295702567 a r s 298848487 299897063 298848487 a r 298848487 299897063 298848487 a r s m 262148135 300945447 262148135 a r 262148135 300945447 4132 a r s 301994215 303042791 301994215 a r 4324 303042791 4324 a r s m a"

theorem tile69 : Covered ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
