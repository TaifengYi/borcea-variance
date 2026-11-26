import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree98 : Tree := lowDegreeTree%
  "6338620514590661135524794728590 6338562486151319633324408833038 s 6338562486151319633324421419150 m 6417848677104929976717945077902 6417790648665588474517559181838 s 6417790648665588474517601128590 m a"
theorem tile98 : SmallCovered 20 ⟨⟨(5/4),(25/16)⟩,⟨(5/8),(3/4)⟩,⟨(1/2),(5/8)⟩,⟨0,(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree98 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
