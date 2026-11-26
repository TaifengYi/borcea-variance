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

private def tree2 : Tree := lowDegreeTree%
  "13194294722563 159383555 4521191968604163 4503599790948355 9029189642485763 9007199422513155 13510799037300747 13550381455912963 13510799037313035 13510799037313035 r s m a 9007199422513155 13510799037300747 a r s 9007199426711555 m a 4503599790948355 19342813122841266205229134 9007199426711555 m a r s 4503599803539459 m a 159383555 19342813118337666577858638 4503599803539459 m a r s"
theorem tile2 : SmallCovered 6 ⟨⟨0,(5/8)⟩,⟨(1/2),1⟩,⟨(1/2),1⟩,⟨0,1⟩⟩ :=
  SmallCovered.of_checks (by decide) (by decide) tables Degree7Ordinary.table CriticalRayCertificate.DegreeSeven.lookup (rule17 6) (rule17_sound (by decide)) tree2 _ (by decide +kernel)

end Borcea.LowDegreeCover.SmallSeven
