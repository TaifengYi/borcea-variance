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

private def tree273 : Tree := lowDegreeTree%
  "1818224433245337839537754382 1818224433321899033031086606 a 544935560607698955 r 1837567246359171906333053454 38685626772603694370263566 s 38685626772603697042059790 m 38685626849164887863596046 38685626849164890719941134 m a 38685626772603694198296718 r s 1818224433245337839558738190 1818224433321899033219842318 a 544935560796454923 r 38685626772603694387053582 s m 1818224433254345038796690446 1818224433326402632654263310 a 4198405 r 38685626781610893629199374 38685626853668487486771726 a 38685626781610893448843534 r s 1818224433254345038800896526 38685626781610893633405454 s m a"
theorem tile273 : SmallCovered 6 ⟨⟨(55/32),(15/8)⟩,⟨(11/16),(3/4)⟩,⟨(9/16),(5/8)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree273 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
