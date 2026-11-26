import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree69 : Tree := lowDegreeTree%
  "5783752577607185570237880742926 6021437065149992093816891388174 a 5783752577607185570237377425934 r 4206596 4206596 a 5783733234794071736171085443598 6021417722336878259750096089358 a r s"
theorem tile69 : SmallCovered 22 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree69 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
