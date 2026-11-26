import Borcea.SmallBank23.Tables
import Borcea.CriticalRayDegreeTwentyThree
import Borcea.Degree23Ordinary.Table
import Borcea.SmallPanelReplay
import Borcea.SmallFiniteBank
import Borcea.StagedSmallBank23.Data

namespace Borcea.LowDegreeCover.StagedSmallBank23

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := Staged.leaf Borcea.LowDegreeCover.SmallBank23.tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 22 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact Staged.covered (by decide) (by decide) Borcea.LowDegreeCover.SmallBank23.tables Degree23Ordinary.table CriticalRayCertificate.DegreeTwentyThree.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.StagedSmallBank23
