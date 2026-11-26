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

private def tree111 : Tree := lowDegreeTree%
  "18036388985315331 18014399658729475 19342813163373662939652238 49579179477377027 49539597062971395 19342813230927658264633486 117185950458662915 19342813230927658277228814 19342813230927658277228686 r s m a 19342813163373663854076046 r s m a 19342813131848465548058766 r s 18036389920706563 18014399692345347 49579179498344451 49539599877345283 4263953 a 49539599877345283 4263953 a r s 49539599881547779 m a 18014399692345347 49579179498344451 49539599877345283 19342813230927658285601038 a 4263985 r s 49539599881547779 m a r s m"
theorem tile111 : SmallCovered 6 ⟨⟨(5/8),(25/32)⟩,⟨(3/4),(7/8)⟩,⟨(7/8),1⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree111 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
