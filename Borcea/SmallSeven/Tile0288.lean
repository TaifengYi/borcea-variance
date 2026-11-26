import Borcea.SmallSeven.Tables
import Borcea.SmallSupportChecks
import Borcea.LowDegreeRule17
import Borcea.CriticalRayDegreeSeven
import Borcea.Degree7Ordinary.Table

namespace Borcea.LowDegreeCover.SmallSeven

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree288 : Tree := lowDegreeTree%
  "4194308 4194308 a 4021917129231417999367 4194308 a 4021917129231417999367 4040575542487592992775 a r 4194308 4194308 4194308 a r s 4021917129231418011655 4206596 a 4021917129231418011655 4040575542487593005063 a r 4206596 4206596 4206596 a r s m 4194308 4194308 4194308 a r 4194308 s 4206596 4206596 4206596 a r 4206596 s m a r 4194308 s 4198404 4198404 a 4198404 4198404 a 4021917129231434780679 4040575542487601385479 a r 4198404"
  "s 4210692 4021917129231468347399 4210692 a r 4210692 s m 4198404 4198404 4198404 a r 4198404 s 4210692 m a r 4198404 s m 4194308 4194308 4194308 a r 4194308 s 4198404 4198404 4198404 a r 4198404 s m a"
theorem tile288 : SmallCovered 6 ⟨⟨(5/4),(25/16)⟩,⟨(1/2),(5/8)⟩,⟨(3/4),(7/8)⟩,⟨0,(1/2)⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree288 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
