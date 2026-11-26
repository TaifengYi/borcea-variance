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

private def tree323 : Tree := lowDegreeTree%
  "4194308 4194308 a 4194308 270799384125101696838795790 4194308 s 4206596 270799384125101696838807822 r 4206596 s m 4194308 a r 4194308 s 4198404 4198404 270799384125101696847188238 r 4198404 s 270799384125101696994002958 4210692 s m 4198404 a r 4198404 s m 4194308 a r 4194319 s 4202500 4202500 4202500 4202500 a r 4202500 s 4263940 4263940 197912092999702 a r 4263940 s m 4202500 a r 4202511 s"
  "m"
theorem tile323 : SmallCovered 6 ⟨⟨(25/16),(15/8)⟩,⟨(1/2),(3/4)⟩,⟨(3/4),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree323 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
