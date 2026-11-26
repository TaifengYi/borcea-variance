import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree10 : Tree := lowDegreeTree%
  "79228162514268867581962104835 79228162514268876378059321347 4206609 2139160387885249705016882638855 4206609 2297616712913787387403225280519 a r s 4227089 2139160387885249705016953962503 4227089 2297616712913787387403296604167 a r s m a 79228162514268876378059321347 4206609 4206609 4206673 2297616712913787387403225280519 2297694084166242723670406476046 r s 2297616712913787387403300802567 2297694084166242723670481998094 r m a 4206609 2297694084166242723670406476046 a r s 4227089 4227089 2297616712913787387403296604167 a 2139237759137705041284135158030 r s m a r s"
theorem tile10 : SmallCovered 20 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree10 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
