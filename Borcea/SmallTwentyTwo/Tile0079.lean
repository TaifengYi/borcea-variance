import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree79 : Tree := lowDegreeTree%
  "4194308 4194308 4194308 a r 4194308 s 4206596 m 4194308 a 4194308 4194308 4194308 a r 4194308 s 4198404 m 4194308 a 4194308 4194308 a 8557028415200446896558131119118 8636256577733162481825016185358 a r 4194308 s 4202500 m 8715446047205612537253361353230 a 8556989722177074854867014517774 8715446047205612537253361352974 a r 8556738265606595011998679826702 s 8556738265606595011998696608014 m 8873650915663670376771394470414 a r 8556718922793481177931913888014 s 8556718922793481177931934872078 m 9190544222907631907477242511886 a r 4194308 s"
theorem tile79 : SmallCovered 21 ⟨⟨(15/8),(5/2)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree79 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
