import Borcea.SmallBank14.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeFourteen
import Borcea.Degree14Ordinary.Table
import Borcea.SmallFiniteBank
import Borcea.SmallBank14.Data

namespace Borcea.LowDegreeCover.SmallBank14

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := smallFiniteChecks tables Degree14Ordinary.table CriticalRayCertificate.DegreeFourteen.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 13 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree14Ordinary.table CriticalRayCertificate.DegreeFourteen.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.SmallBank14
