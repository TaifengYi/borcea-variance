import Borcea.PrunedBank11.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeEleven
import Borcea.Degree11Ordinary.Table
import Borcea.SmallFiniteBank
import Borcea.PrunedBank11.Data

namespace Borcea.LowDegreeCover.PrunedBank11

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := smallFiniteChecks tables Degree11Ordinary.table CriticalRayCertificate.DegreeEleven.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 10 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree11Ordinary.table CriticalRayCertificate.DegreeEleven.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.PrunedBank11
