import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "383783147 275779819 275779819 4325 r s 418386443 495981067 418386443 418386443 4613 r s 498078251 89979884075 90533532203 90533533483 5924 s m a 4645 r s m a 4613 r s m a"

theorem tile232 : Covered ⟨⟨(25/16),(105/64)⟩,⟨(25/32),(13/16)⟩,⟨(11/16),(23/32)⟩,⟨(3/4),(7/8)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
