import Borcea.LowDegreeGeneralInputs
import Borcea.SixScalar.PackedTables
import Borcea.Degree6Ordinary.Table
import Borcea.FastSixTail.Data

namespace Borcea.LowDegreeCover.FastSixTail
open FiniteCells FastCover

set_option maxRecDepth 32000
set_option maxHeartbeats 0

def leaf := degreeChecks SixScalar.tables Degree6Ordinary.table

theorem resolve (bank : Bank) (hbank : bank.test leaf = true) (t : Tree) (b : Region)
    (ok : check (fun j => (bank.get j).region) t b = true) : DegreeCovered 5 b.val := by
  intro w hz hv c hc hb
  obtain ⟨i,hi⟩ := FastCover.covered (fun j => (bank.get j).region) t ok hb
  exact DegreeCovered.of_checks (by decide) (by decide) SixScalar.tables Degree6Ordinary.table (.leaf (bank.get i).hint) _ (bank.valid hbank i) w hz hv c hc hi

end Borcea.LowDegreeCover.FastSixTail
