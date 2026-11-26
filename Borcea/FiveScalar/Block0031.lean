import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "73404643 74453227 114299243 114299243 r 115347819 134332803 4484 s m 114299243 114299243 s 124785035 124785035 r 125833611 4484 s 130028144 130028144 r 4708 s m 124785035 124785040 124785035 r s 132125296 128979568 a 128979568 r 132125296 157291184 4772 s m 128979568 158339760 158339760 158339760 r s m a 4708 128979568 158339760 158339760 4772 r s m a r s m a 4484 124785035 128979563 128979563 r 4708 4708 a 4708 r s m a r s m a 4452 114299243 124785035 4484 4484 a 4484"
  "r s m a r s m a"

theorem tile31 : Covered ⟨⟨(25/32),(15/16)⟩,⟨(15/16),1⟩,⟨(15/16),1⟩,⟨(3/4),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
