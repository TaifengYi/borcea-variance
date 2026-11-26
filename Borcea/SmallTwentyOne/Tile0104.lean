import Borcea.SmallTwentyOne.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyOne

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree104 : Tree := lowDegreeTree%
  "8794635524093653710313030158350 9111548174150729075085744800014 a 8794635524093653710313059516686 r 8794403410336287701511515930894 s 8794403410336287701511541109006 m 9428228710450438431056848748814 a 8794403410336287701511478182158 r 8794461438775629203711864079374 8794461438775629203711901827342 8794461438775629203711927005710 4206593 r m 9428151339197983094789667554445 a r s"
theorem tile104 : SmallCovered 20 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup tree104 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyOne
