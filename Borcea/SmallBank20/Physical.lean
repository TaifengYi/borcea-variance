import Borcea.SmallBank20.Tables
import Borcea.SmallFiniteChecks
import Borcea.CriticalRayDegreeTwenty
import Borcea.Degree20Ordinary.Table
import Borcea.SmallFiniteBank
import Borcea.SmallBank20.Data

namespace Borcea.LowDegreeCover.SmallBank20

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := smallFiniteChecks tables Degree20Ordinary.table CriticalRayCertificate.DegreeTwenty.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 19 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact SmallCovered.of_finiteChecks (by decide) (by decide) tables Degree20Ordinary.table CriticalRayCertificate.DegreeTwenty.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.SmallBank20
