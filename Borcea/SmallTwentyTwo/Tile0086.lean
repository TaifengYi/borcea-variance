import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree86 : Tree := lowDegreeTree%
  "6100916684234740777878426747022 6100665227664260935010087862798 s 6100665227664260935010113032334 m 6338601171777547301457932320910 6338349715207067458589593436686 s 6338349715207067458589635383438 m a"
theorem tile86 : SmallCovered 21 ⟨⟨(5/4),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree86 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
