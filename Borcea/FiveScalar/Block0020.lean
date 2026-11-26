import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "112201963 116498947 m 74453227 74453227 s 113250827 113250827 r 4612 4612 a 113250827 r s m a 112201963 74453227 a r 112201963 112201963 r 4324 4324 a 117444843 4324 a r s 118604291 4612 a 118604291 116396551 a r 4612 4612 a 118493703 4612 a r s m 4324 74453227 r 4324 s 4612 4612 4612 a r 4612 s m a 112201963 112201963 s 116396555 116396555 r 118493707 119661091 119542320 119542315 r s m 116396555 120590887 120590891 r 4644 s m a 118493707 116396555"
  "120590891 120590891 120590891 r s m a r s m 74453227 4324 74453227 r s 121639435 4612 a 113250827 r 4612 121639435 122688043 4644 s m 4612 a r s m a r s"

theorem tile20 : Covered ⟨⟨(55/64),(15/16)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),1⟩,⟨(3/4),(7/8)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
