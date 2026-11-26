import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree12 : Tree := lowDegreeTree%
  "633825300114150817506795728899 633825300114150755934148767747 4206609 2218388550399518546210037182471 4206609 2059932225370980863823694540807 a r s 4222993 2218388550399518546210125279239 4222993 2059932225370980863823782637575 a r s m a 633825300114150755934148767747 2218504607278201550610808975630 4206641 2060009596623436200090875736334 a 2218465921651973882477218377998 r s 4222993 4222993 2060009596623436200090963833102 a 2218465921651973882477306474638 r s m a r s"
theorem tile12 : SmallCovered 22 ⟨⟨(5/8),(15/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree12 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
