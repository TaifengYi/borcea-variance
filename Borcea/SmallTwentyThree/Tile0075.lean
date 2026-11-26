import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree75 : Tree := lowDegreeTree%
  "5784004034177665413105670160526 5783752577607185570237331276046 s 5783752577607185570237369028750 m 6021688521720471936685192511630 6021437065149992093816853627150 s 6021437065149992093816887185550 m a"
theorem tile75 : SmallCovered 22 ⟨⟨(5/4),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree75 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
