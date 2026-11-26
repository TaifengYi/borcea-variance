import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "34607107 35708931 33558535 a 35708931 33595395 33558535 36757507 33558535 a r s 37789731 37752871 38854691 37752871 a r s m a r 35655687 4100 a 35655687 39931907 35655687 a r 35655687 39849991 4100 a r s 40980515 40898599 41947171 4132 a r s m 33558535 36704263 33558535 a r 4100 s 37752871 38801447 37752871 a r 4132 s m a r s a"

theorem tile1 : Covered ⟨⟨0,(5/4)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
