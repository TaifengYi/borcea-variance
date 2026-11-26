import Borcea.SmallBank22.Tables
import Borcea.CriticalRayDegreeTwentyTwo
import Borcea.Degree22Ordinary.Table
import Borcea.SmallPanelReplay
import Borcea.SmallFiniteBank
import Borcea.StagedSmallBank22.Data

namespace Borcea.LowDegreeCover.StagedSmallBank22

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := Staged.leaf Borcea.LowDegreeCover.SmallBank22.tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 21 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact Staged.covered (by decide) (by decide) Borcea.LowDegreeCover.SmallBank22.tables Degree22Ordinary.table CriticalRayCertificate.DegreeTwentyTwo.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.StagedSmallBank22
