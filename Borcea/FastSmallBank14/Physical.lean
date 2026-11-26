import Borcea.SmallBank14.Tables
import Borcea.CriticalRayDegreeFourteen
import Borcea.Degree14Ordinary.Table
import Borcea.SmallFastReplay
import Borcea.SmallFiniteBank
import Borcea.FastSmallBank14.Data

namespace Borcea.LowDegreeCover.FastSmallBank14

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := FastReplay.leaf Borcea.LowDegreeCover.SmallBank14.tables Degree14Ordinary.table CriticalRayCertificate.DegreeFourteen.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 13 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact FastReplay.covered (by decide) (by decide) Borcea.LowDegreeCover.SmallBank14.tables Degree14Ordinary.table CriticalRayCertificate.DegreeFourteen.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.FastSmallBank14
