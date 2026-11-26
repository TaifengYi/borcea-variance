import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "303042795 301994219 311431403 301994219 356520459 356520459 356520459 r s m a 301994219 r s 309334379 312480107 309334379 35462320487 36276015463 a 309334379 r s 358617483 35462320519 36276015495 a 358617483 r s m a 309334379 r s m a 301994219 r"

theorem tile157 : Covered ⟨⟨(45/32),(25/16)⟩,⟨(3/4),(7/8)⟩,⟨(5/8),(11/16)⟩,⟨(3/4),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
