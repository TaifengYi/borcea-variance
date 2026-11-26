import Borcea.SmallBank17.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeSeventeen
import Borcea.Degree17Ordinary.Table
import Borcea.SmallFiniteBank
import Borcea.SmallBank17.Data

namespace Borcea.LowDegreeCover.SmallBank17

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := smallFiniteChecks tables Degree17Ordinary.table CriticalRayCertificate.DegreeSeventeen.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 16 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree17Ordinary.table CriticalRayCertificate.DegreeSeventeen.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.SmallBank17
