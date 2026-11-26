import Borcea.LowDegreeGeneralInputs
import Borcea.Degree6Ordinary.Table
import Borcea.SixScalar.Tables

namespace Borcea.LowDegreeCover.SixScalar

open FiniteCells

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def tree : Tree := lowDegreeTree%
  "378024230915 360781447179 386551250955 360781447179 360781459467 360781459467 360781459467 r s m a 4194305 r s 395187326979 403731124235 395141189643 635659358219 395141189643 712968826891 712968826891 712968826891 r s m a 395141189643 r s 644249346059 652839280651 644249346059 893357449227 644249346059 953487015947 953487016078 s m a 644249346059 r s 901947404299 910537338891 901947404299 1005026619403 901947404299 a 901947404299 r s 1013616562187 1047976300555 1013616562187 a 1013616562187 r s m a 901947404299 r s m a 644249346059 r s m a 4198401 r s m a"

theorem tile10 : DegreeCovered 5 ⟨⟨(5/8),(5/4)⟩,⟨(3/4),1⟩,⟨(1/2),(3/4)⟩,⟨0,1⟩⟩ :=
  DegreeCovered.of_checks (by decide) (by decide) tables Degree6Ordinary.table tree _ (by decide +kernel)

end Borcea.LowDegreeCover.SixScalar
