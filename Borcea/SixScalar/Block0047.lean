import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "17630844948487 26435527905287 a 678609031175 2353646276615 228780027154439 a r 678609031175 2353646276615 228780027154439 a r s 721558765575 m 26435527905287 70415993016327 88016768995335 a r 26435527905287 70415993016327 88016768995335 a r s 730148700167 m a r 4198404 s 687199023111 738738630663 687199023111 a r 4255748 s m 4198404 4198404 a 35188671254535 747328507911 123209731018759 a r 4198404 s 755918503943 m 4198404 a r 4198404 s 4255748 4255748 a 704378892295 4255748 a r 4255748 s m a"

theorem tile47 : DegreeCovered 5 ⟨⟨(35/32),(5/4)⟩,⟨(5/8),(11/16)⟩,⟨(13/16),(7/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
