import Borcea.RefinedSmallBank8.Tables
import Borcea.CriticalRayDegreeEight
import Borcea.Degree8Ordinary.Table
import Borcea.SmallIndex8
import Borcea.SmallFastReplay
import Borcea.SmallFiniteBank
import Borcea.FastRefinedSmallBank8.Data

namespace Borcea.LowDegreeCover.FastRefinedSmallBank8

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := FastReplay.leaf Borcea.LowDegreeCover.RefinedSmallBank8.tables SmallIndex8.ordinary SmallIndex8.critical

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 7 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact FastReplay.covered (by decide) (by decide) Borcea.LowDegreeCover.RefinedSmallBank8.tables SmallIndex8.ordinary SmallIndex8.critical (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.FastRefinedSmallBank8
