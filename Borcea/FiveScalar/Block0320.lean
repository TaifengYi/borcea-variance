import Borcea.LowDegreeScalarInputs
import Borcea.FiveScalar.Tables

namespace Borcea.LowDegreeCover.FiveScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4484 4484 4484 a r 4484 s 4708 m 4484 a 4484 83779654027 r 4484 s 4740 83779654283 r 4740 s m 4484 a 83779654027 83779654027 s 673190539 673190539 s m 84353225099 84353225099 s 84353225355 84353225355 s m a r 4484 4484 4484 a r s 4708 83779654251 r 4708 s 4772 83779654315 r 4772 s m 4708 a 671093355 671093355 s 672141995 83779654315 672141995 r s m 84353225323 4708 s 84353225387 84353225387 r 4772 s m a r 4708 4708 4708 a r s"
  "m 4484 84863881611 4484 s 84863881867 4740 s m 4484 a r 4484 s 4708 84863881835 4708 s 4772 84863881899 r 4772 s m 4708 a r 4708 s m a r"

theorem tile320 : Covered ⟨⟨(95/64),(195/128)⟩,⟨(25/32),(13/16)⟩,⟨(49/64),(25/32)⟩,⟨(15/16),1⟩⟩ :=
  Covered.of_checks tables tree _ (by decide +kernel)

end Borcea.LowDegreeCover.FiveScalar
