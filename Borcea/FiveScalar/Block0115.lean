import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "48365047847 48634531879 a 276828203 r 48365047847 48634531879 a 48365047847 48634531879 a r s 389026055 389026059 r 389026055 48365048071 48634532103 a r s m 19608899623 19878383655 a 264245291 r 19608899623 19878383655 a 19608899623 19878383655 a r s 19608899847 19878383879 a 279974155 r 19608899847 19878383879 a 19608899847 19878383879 a r s m a 264245291 r"

theorem tile115 : Covered ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(9/16)⟩,⟨(1/2),(3/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
