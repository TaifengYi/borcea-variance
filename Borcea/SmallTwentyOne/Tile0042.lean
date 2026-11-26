import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree42 : Tree := lowDegreeTree%
  "158553039094106852720524656782 317009364122644535106833744398 a 158553039094106852720491102286 r 158533696280993018653695803662 s 158533696280993018653708390542 m 475465689151182217493197357582 237781201608375693913658229006 a 475465689151182217493172191374 r 475446346338068383426376892686 s 475446346338068383426737606798 m a"
theorem tile42 : SmallCovered 20 ⟨⟨(15/16),(5/4)⟩,⟨(5/8),(3/4)⟩,⟨(5/8),(3/4)⟩,⟨0,(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree42 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
