import Borcea.SmallTwentyThree.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyThree

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree18 : Tree := lowDegreeTree%
  "79344219392951845594593235214 317028706935758369173612269838 a 79344219392951845594098307342 r 79363562206065679661388534030 79305533766724177461002637838 s 79305533766724177461036208654 m 316990021309530701040021672974 a 79305533766724177460507709710 r s"
theorem tile18 : SmallCovered 22 ⟨⟨(15/16),(35/32)⟩,⟨(3/8),(1/2)⟩,⟨(5/8),(3/4)⟩,⟨(1/4),(1/2)⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup tree18 _ (by decide +kernel)


end Borcea.LowDegreeCover.SmallTwentyThree
