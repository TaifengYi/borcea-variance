import Borcea.GuardedPrunedBank13
import Borcea.CriticalRayDegreeThirteen
import Borcea.DeferredOrdinary13
import Borcea.SmallFastReplay
import Borcea.SmallFiniteBank
import Borcea.FastPrunedBank13.Data

namespace Borcea.LowDegreeCover.FastPrunedBank13

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := FastReplay.leaf Borcea.LowDegreeCover.GuardedPrunedBank13.tables DeferredOrdinary13.table CriticalRayCertificate.DegreeThirteen.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 12 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact FastReplay.covered (by decide) (by decide) Borcea.LowDegreeCover.GuardedPrunedBank13.tables DeferredOrdinary13.table CriticalRayCertificate.DegreeThirteen.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.FastPrunedBank13
