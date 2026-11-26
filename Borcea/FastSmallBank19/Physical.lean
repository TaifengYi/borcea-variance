import Borcea.SmallBank19.Tables
import Borcea.CriticalRayDegreeNineteen
import Borcea.DeferredOrdinary19
import Borcea.SmallFastReplay
import Borcea.SmallFiniteBank
import Borcea.FastSmallBank19.Data

namespace Borcea.LowDegreeCover.FastSmallBank19

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := FastReplay.leaf Borcea.LowDegreeCover.SmallBank19.tables DeferredOrdinary19.table CriticalRayCertificate.DegreeNineteen.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 18 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact FastReplay.covered (by decide) (by decide) Borcea.LowDegreeCover.SmallBank19.tables DeferredOrdinary19.table CriticalRayCertificate.DegreeNineteen.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.FastSmallBank19
