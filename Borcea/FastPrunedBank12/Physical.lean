import Borcea.GuardedPrunedBank12
import Borcea.CriticalRayDegreeTwelve
import Borcea.DeferredOrdinary12
import Borcea.SmallFastReplay
import Borcea.SmallFiniteBank
import Borcea.FastPrunedBank12.Data

namespace Borcea.LowDegreeCover.FastPrunedBank12

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := FastReplay.leaf Borcea.LowDegreeCover.GuardedPrunedBank12.tables DeferredOrdinary12.table CriticalRayCertificate.DegreeTwelve.lookup

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 11 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact FastReplay.covered (by decide) (by decide) Borcea.LowDegreeCover.GuardedPrunedBank12.tables DeferredOrdinary12.table CriticalRayCertificate.DegreeTwelve.lookup (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.FastPrunedBank12
