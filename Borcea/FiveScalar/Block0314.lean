import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4324 4324 a 37071884519 83779653863 84353224935 a r 4324 4324 4324 a r s 37071886023 83779655367 84353226439 a r 5828 5828 5828 a r s m 4324 4324 4324 a r 4324 s 5828 5828 5828 a r 5828 s m a r 4324 s 4612 4612 a 37071884807 83779654151 84353225223 a r 4612 s 37071884839 83779654183 4644 a r 4644 s m 4612 4612 4612 a r 4612 s 4644 4644 4644 a r 4644 s m a r 4612 s m 4324 4324"
  "4324 a r 4324 s 4612 4612 4612 a r 4612 s m a"

theorem tile314 : Covered ⟨⟨(95/64),(25/16)⟩,⟨(3/4),(25/32)⟩,⟨(3/4),(25/32)⟩,⟨(3/4),(7/8)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
