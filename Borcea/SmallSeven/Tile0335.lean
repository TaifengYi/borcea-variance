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

private def tree335 : Tree := lowDegreeTree%
  "4194308 4194308 4194308 a r 4194308 s 4198404 m 4194308 a 4194308 4194308 4194308 a r 4194308 s 4206596 4206596 4206596 a r 4206596 s m 4194308 a 116056879241450760286765582 135399692355284827082076686 116056879241450760286777870 s m 116056879254961559173071374 a r 4194308 77371253013782626700362254 r s 4198404 4198404 4198404 a r 4198404 s 4210692 4210692 4210692 a r 4210692 s m 4198404 a 116056879241450760311936014 116056879254961559177269774 a"
  "r 4198404 77371253013782626704561166 r s m 4194308 4194308 a 116056879250457959533117966 r 4194308 s 4198404 116056879250457959558287886 r 4198404 s m a r"
theorem tile335 : SmallCovered 6 ⟨⟨(15/8),(35/16)⟩,⟨(1/2),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree335 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
