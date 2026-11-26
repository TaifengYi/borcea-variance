import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "48365047847 48634531879 a 48365047847 48634531879 a r 48365047847 48634531879 a 48365047847 48634531879 a r s 389026055 48365048071 48634532103 a r 389026055 48365048071 48634532103 a r s m 19608899623 19878383655 a 19608899623 19878383655 a r 19608899623 4132 a 19608899623 19878383655 a r s 19608899847 19878383879 a 19608899847 19878383879 a r 4356 4356 a 19608899847 19878383879 a r s m a"

theorem tile116 : Covered ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(11/16)⟩,⟨(9/16),(5/8)⟩,⟨(1/2),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
