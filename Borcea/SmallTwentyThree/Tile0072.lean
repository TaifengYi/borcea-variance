import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree72 : Tree := lowDegreeTree%
  "4194308 4194308 4194308 a r 4194308 s 4206596 m 4194308 a 4194308 4194308 4194308 a r 4194308 s 4198404 m 4194308 a 4194308 4194308 a 8240096414933113324161036452366 r 8240077072119999490094241153294 s 4202500 m 8398533397148537172480587989518 a 8240077072119999490094245347854 r 8239825615549519647225906462990 s 8239825615549519647225923244302 m 8556738265606595011998621106446 a r 8239806272736405813159140524302 s 8239806272736405813159161508110 m 8873631572850556542704469148174 a r 4194308 s"
theorem tile72 : SmallCovered 22 ⟨⟨(15/8),(5/2)⟩,⟨0,(1/2)⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree72 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
