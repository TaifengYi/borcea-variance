import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "4251652 4251652 a 8933536227470 r 4251652 s 4276228 4276228 a 2357915574943790 2357915575025710 4358148 s m 4276228 a r 4276228 s m 4251652 a 8933536227374 9208414158894 4276228 s m 8847636881550 a r 4251663 s 4272132 2357915574939790 4272132 s 4395012 11020890476555 r 4395012 s m 4272132 a r 4272132 s 4280324 4280324 11003710492718 r 4280324 s 4399108 4399108 4399108 a r 4399108 s m 4280324 a r 4280324 s m 4272132 a 8950716117134 4272132 s 11003710492718 11029480415374 m 9225594032174 a 9225594032174 r 4280324 s m 8942126182446 4272132"
  "s 4280324 4280324 a 9234183966766 r 4280324 s m a r 4272143 s m"

theorem tile196 : DegreeCovered 5 ⟨⟨(85/64),(45/32)⟩,⟨(3/4),(13/16)⟩,⟨(13/16),(7/8)⟩,⟨(3/4),1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
