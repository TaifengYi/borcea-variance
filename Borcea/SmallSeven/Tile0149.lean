import Borcea.SmallSeven.Tables
import Borcea.SmallSupportChecks
import Borcea.LowDegreeRule17
import Borcea.CriticalRayDegreeSeven
import Borcea.Degree7Ordinary.Table

namespace Borcea.LowDegreeCover.SmallSeven

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

private def tree149 : Tree := lowDegreeTree%
  "40571980302331907 386856262402782129469600014 483570327971952463509033230 386856262402782129528345102 386856262546897317608395022 928455029734251187880980750 386856262546897317612614670 s m a 386856262402782129532539150 r s m a 40571980302331907 386856262402782129469600014 a r"
theorem tile149 : SmallCovered 6 ⟨⟨(25/32),(55/64)⟩,⟨(13/16),(7/8)⟩,⟨(15/16),(31/32)⟩,⟨(7/8),1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree149 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
