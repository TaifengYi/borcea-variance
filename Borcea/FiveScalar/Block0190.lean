import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4164 4164 45139628107 r 4164 s 4964 45139628907 r 4964 s m 4164 a r 4164 s 4260 4260 45139628203 r 4260 s 4996 45139628939 r 4996 s m 4260 a r 4260 s m 4164 a 45139628107 4164 45139628107 r s 45139628907 4964 45139628907 r s m 45947031627 4164 s 45947032427 4964 s m a 4165 r 4164 4164 a 362811467 r s 45139628203 4260 45139628203 r s 45139628939 4996 45139628939 r s m 45947031723 4260 s 45947032459 4996 s m a 4261 r"
  "4260 4260 a 467669163 4261 a r s m 46751289419 4164 s 4964 4965 r 4964 s m 4164 a 4165 r 4164 4165 r s 4260 4261 r 4260 s 4996 4997 r 4996 s m 4260 a 4261 r 4260 4261 r s m a r"

theorem tile190 : Covered ⟨⟨(105/64),(55/32)⟩,⟨(3/4),(13/16)⟩,⟨(23/32),(3/4)⟩,⟨(1/4),(3/8)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
