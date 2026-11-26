import Borcea.SmallBank15.Tables
import Borcea.SmallPanelChoices
import Borcea.CriticalRayDegreeFifteen
import Borcea.Degree15Ordinary.Table
import Borcea.SmallFiniteBank
import Borcea.SmallBank15.Data

namespace Borcea.LowDegreeCover.SmallBank15

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := SmallPanelChoices.leaf tables Degree15Ordinary.table CriticalRayCertificate.DegreeFifteen.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 14 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact SmallPanelChoices.covered (by decide) (by decide) tables Degree15Ordinary.table CriticalRayCertificate.DegreeFifteen.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.SmallBank15
