import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "270536779 425726027 270536779 270536875 4271 s m a 270536779 r s 270536843 425726091 4228 s 428871883 4292 s m 270536843 4239 s 427823307 4303 s m a 270536843 r s m 260051019 4164 4164 a 4165 r s 260051083 4229 r 4228 4228 a 4229 r s m a"

theorem tile273 : Covered ⟨⟨(45/32),(25/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),(13/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
