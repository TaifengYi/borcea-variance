import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4132 4132 a 69299867691 4132 s 69299869291 5732 s m 4132 69848272939 r 4132 s 5732 69848274539 r 5732 s m a r 4132 s 5668 5668 a 5668 69299869227 r 5668 s 5764 69299869323 r 5764 s m 5668 a r 5668 s m 4132 4132 4132 a r 4132 s 5668 5668 5668 a r 5668 s m a 46751289387 69299867691 4132 s 69299869291 5732 s m 4132 a 4133 r s 46751290923 69299869227 5668 s 5764 m 5668 a 5669 r s"
  "m 47558692907 4132 4133 r s 47558694443 5669 r 5668 5669 r s m a r 4132 4132 4132 4132 a r 4132 s 5668 5668 5668 a r 5668 s m 4132 a r s 4388 4388 69299867947 r 4388 s 5796 69299869355 r 5796 s m 4388 a r 4388 s 4580 4580 69299868139 r 4580 s 6052 m 4580 a r 4580 s m 4388 a 46751289643 4388 4388 a 4389 r s 46751289835 4580 4580 a 4581 r s m 68496658731"
  "4388 a 4389 r 4388 4389 r s 4581 4580 4581 r s m a r 4388 4388 4388 a r s m"

theorem tile220 : Covered ⟨⟨(215/128),(55/32)⟩,⟨(3/4),(25/32)⟩,⟨(11/16),(23/32)⟩,⟨(1/2),(5/8)⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
