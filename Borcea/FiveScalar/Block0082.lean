import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "48365047815 48634531847 a 272633867 r 48365047815 48634531847 a 48365047815 48634531847 a r s 48365047911 48634531943 a 272633963 r 48365047911 48634531943 a 48365047911 48634531943 a r s m 19608899591 19878383623 a 259002379 r 19608899591 19878383623 a 19608899591 19878383623 a r s 19608899687 19878383719 a 259002475 r 19608899687 19878383719 a 19608899687 19878383719 a r s m a 259002379 r"

theorem tile82 : Covered ⟨⟨(55/32),(15/8)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(9/16)⟩,⟨0,(1/4)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
