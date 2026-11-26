import Borcea.SmallBank18.Tables
import Borcea.CriticalRayDegreeEighteen
import Borcea.DeferredOrdinary18
import Borcea.SmallFastReplay
import Borcea.SmallFiniteBank
import Borcea.FastSmallBank18.Data

namespace Borcea.LowDegreeCover.FastSmallBank18

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := FastReplay.leaf Borcea.LowDegreeCover.SmallBank18.tables DeferredOrdinary18.table CriticalRayCertificate.DegreeEighteen.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 17 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact FastReplay.covered (by decide) (by decide) Borcea.LowDegreeCover.SmallBank18.tables DeferredOrdinary18.table CriticalRayCertificate.DegreeEighteen.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.FastSmallBank18
