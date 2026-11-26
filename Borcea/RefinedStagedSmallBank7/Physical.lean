import Borcea.SmallBank7.Tables
import Borcea.CriticalRayDegreeSeven
import Borcea.Degree7Ordinary.Table
import Borcea.SmallIndex7
import Borcea.SmallPanelReplay
import Borcea.SmallFiniteBank
import Borcea.RefinedStagedSmallBank7.Data

namespace Borcea.LowDegreeCover.RefinedStagedSmallBank7

open FiniteCells FiniteExclusions
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open FastCover

def checkLeaf : Hint → Cell → Bool := Staged.leaf Borcea.LowDegreeCover.SmallBank7.tables SmallIndex7.ordinary SmallIndex7.critical

theorem resolve (rows : bank.test checkLeaf=true) (t : Tree) (b : Region)
    (geom : FastCover.check (fun j => (bank.get j).region) t b=true) : SmallCovered 6 b.val := by
  intro w hz hv hf c hc within
  obtain ⟨j,hj⟩ := FastCover.covered _ t geom within
  exact Staged.covered (by decide) (by decide) Borcea.LowDegreeCover.SmallBank7.tables SmallIndex7.ordinary SmallIndex7.critical (.leaf (bank.get j).hint) _ (bank.valid rows j) w hz hv hf c hc hj

end Borcea.LowDegreeCover.RefinedStagedSmallBank7
