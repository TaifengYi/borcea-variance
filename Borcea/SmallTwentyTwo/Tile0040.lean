import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree40 : Tree := lowDegreeTree%
  "158572381907220686787315761294 396256869450027210366791975438 a 158572381907220686787278012494 r 158533696280993018653687415054 s 158533696280993018653691613326 m 237800544421489527980457722126 317028706935758369173616460046 a 237800544421489527980445139086 r 237761858795261859846854541582 s 237761858795261859847206867086 m a"
theorem tile40 : SmallCovered 21 ⟨⟨(15/16),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree40 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
