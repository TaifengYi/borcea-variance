import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "48365047879 48634531911 a 272633931 r 48365047879 48634531911 a 48365047879 48634531911 a r s 48365047943 48634531975 a 272633995 r 48365047943 48634531975 a 48365047943 48634531975 a r s m 19608899655 19878383687 a 259002443 r 19608899655 19878383687 a 19608899655 19878383687 a r s 19608899719 19878383751 a 259002507 r 19608899719 19878383751 a 19608899719 19878383751 a r s m a 259002443 r"

theorem tile84 : Covered ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(9/16)⟩,⟨(1/4),(1/2)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
