import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "369371381763 378024230915 360781447175 a 378024230915 386597388291 360781447175 a 386597388291 360781447175 a r 386551250951 360781447175 a 386551250951 360781447175 a r s 395187326979 395141189639 403731124231 395141189639 a r s m a r 377961316359 4194308 a 412417523715 377961316359 a 412417523715 377961316359 a r 412321054727 4194308 a 412321054727 4194308 a r s 420910993415 429597396995 420910993415 a r 420910993415 429500928007 4198404 a r s m 4194308 4194308 a 386551250951 360781447175 a r 4194308 s 395141189639 403731124231 395141189639 a r 4198404 s m a r s a"

theorem tile1 : DegreeCovered 5 ⟨⟨0,(5/4)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
