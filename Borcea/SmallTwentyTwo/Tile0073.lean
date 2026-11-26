import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree73 : Tree := lowDegreeTree%
  "6100916684234740777879030739214 6100665227664260935010691854606 s 6100665227664260935010696066062 m 6338349715207067458589639586318 a 6100665227664260935010691854606 6338349715207067458589639586062 a r 4206596 4206596 a 6100684570477374769077487153422 6100645884851147100943896555790 s 6100645884851147100943900766734 m 6338330372393953624522844287246 a r s"
theorem tile73 : SmallCovered 21 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree73 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
