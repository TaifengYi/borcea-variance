import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree30 : Tree := lowDegreeTree%
  "4206596 4206596 a 4206596 159191351926863376925348344334 r 4206596 s 4231169 159191351926863376925352562958 4231169 s r m 4206596 a 158649753159676023055079977230 317106078188213705441410035982 a r 4206596 4206596 4206596 a r s 4227076 4227076 a 158649753159676023055092580622 317106078188213705441414250766 a r 4227076 4227076 4227076 a r s m 4206596 475562403216751387827194835214 r 4206596 s 4227076 475562403216751387827761086734 r 4227076 s m a r 4206596 4206596 4206596 a r s"
theorem tile30 : SmallCovered 20 ⟨⟨(15/16),(5/4)⟩,⟨(1/4),(1/2)⟩,⟨(3/4),1⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree30 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
