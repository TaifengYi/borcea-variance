import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree19 : Tree := lowDegreeTree%
  "475465689151182217493600014862 237781201608375693914018943246 a 475465689151182217493532905742 r 475794516974117396629120094734 4198404 s 4222980 m 4198404 a 475446346338068383426737607182 r s"
theorem tile19 : SmallCovered 20 ⟨⟨(35/32),(5/4)⟩,⟨(3/8),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree19 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
