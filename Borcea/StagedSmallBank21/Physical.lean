import Borcea.SmallBank21.Tables
import Borcea.CriticalRayDegreeTwentyOne
import Borcea.Degree21Ordinary.Table
import Borcea.SmallPanelReplay
import Borcea.SmallFiniteBank
import Borcea.StagedSmallBank21.Data

namespace Borcea.LowDegreeCover.StagedSmallBank21

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := Staged.leaf Borcea.LowDegreeCover.SmallBank21.tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 20 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact Staged.covered (by decide) (by decide) Borcea.LowDegreeCover.SmallBank21.tables Degree21Ordinary.table CriticalRayCertificate.DegreeTwentyOne.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.StagedSmallBank21
