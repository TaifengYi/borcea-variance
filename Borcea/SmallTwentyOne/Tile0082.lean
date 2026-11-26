import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree82 : Tree := lowDegreeTree%
  "6338620514590661135525486801166 6338562486151319633325100904974 s 6338620514590661135525491015950 6338562486151319633325105119502 s m 6417848677104929976717991227662 4206596 s 6417790648665588474518280634894 m a 6338562486151319633325100904718 6417790648665588474517605331214 a r 4206596 4206596 a 6338349715207067458590352617742 6338330372393953624523557318926 s 6338349715207067458590356832526 6338330372393953624523561533710 s m 6417558534908222465716061745422 a r s"
theorem tile82 : SmallCovered 20 ⟨⟨(5/4),(25/16)⟩,⟨(1/4),(1/2)⟩,⟨(1/2),(3/4)⟩,⟨(1/2),1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree82 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
