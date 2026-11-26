import Borcea.RefinedSmallBank9.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeNine
import Borcea.Degree9Ordinary.Table
import Borcea.SmallFiniteBank
import Borcea.RefinedSmallBank9.Data

namespace Borcea.LowDegreeCover.RefinedSmallBank9

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := smallFiniteChecks tables Degree9Ordinary.table CriticalRayCertificate.DegreeNine.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 8 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree9Ordinary.table CriticalRayCertificate.DegreeNine.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.RefinedSmallBank9
