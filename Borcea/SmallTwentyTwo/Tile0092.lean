import Borcea.SmallTwentyTwo.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table

namespace Borcea.LowDegreeCover.SmallTwentyTwo

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree92 : Tree := lowDegreeTree%
  "8556738265606595011998679826958 8873650915663670376771394470158 a 8556738265606595011998709186830 r 8556718922793481177931913888014 s 8556718922793481177931934871822 m 9190544222907631907477242511630 a 8556718922793481177931871944974 r 8556796294045936514199053141006 8556796294045936514199095083278 8556796294045936514199116067342 4206593 r m 9190466851655176571210061317261 a r s"
theorem tile92 : SmallCovered 21 ⟨⟨(15/8),(5/2)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup tree92 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallTwentyTwo
