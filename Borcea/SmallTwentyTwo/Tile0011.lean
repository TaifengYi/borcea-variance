import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree11 : Tree := lowDegreeTree%
  "79228162514268929154596483075 79228162514268871979996033027 4206609 2139160387885249705016865861639 4206609 2218388550399518546210037182471 a r s 4222993 2139160387885249705016941375495 4222993 2218388550399518546210112696327 a r s m a 79228162514268871979996033027 4206609 4206609 2218465921651973882477218378766 a 2139237759137705041284047057166 r s 4222993 4222993 2218465921651973882477293891854 a 2139237759137705041284122571022 r s m a r s"
theorem tile11 : SmallCovered 21 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree11 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
