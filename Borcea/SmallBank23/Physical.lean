import Borcea.SmallBank23.Tables
import Borcea.SmallPanelChoices
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table
import Borcea.SmallFiniteBank
import Borcea.SmallBank23.Data

namespace Borcea.LowDegreeCover.SmallBank23

open FiniteCells FiniteExclusions
set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := SmallPanelChoices.leaf tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 22 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact SmallPanelChoices.covered (by decide) (by decide) tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.SmallBank23
