import Borcea.RefinedSmallBank10.Tables
import Borcea.CriticalRayDegreeTen
import Borcea.DeferredOrdinary10
import Borcea.SmallIndex10
import Borcea.SmallFastReplay
import Borcea.SmallFiniteBank
import Borcea.FastRefinedSmallBank10.Data

namespace Borcea.LowDegreeCover.FastRefinedSmallBank10

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := FastReplay.leaf Borcea.LowDegreeCover.RefinedSmallBank10.tables SmallIndex10.ordinary SmallIndex10.critical

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 9 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact FastReplay.covered (by decide) (by decide) Borcea.LowDegreeCover.RefinedSmallBank10.tables SmallIndex10.ordinary SmallIndex10.critical (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.FastRefinedSmallBank10
