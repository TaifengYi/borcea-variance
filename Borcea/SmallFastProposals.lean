import Borcea.SmallFastReplay
import Borcea.SmallPanelProposals

namespace Borcea.LowDegreeCover.FastReplay

open FiniteCells FiniteExclusions

def candidate {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (h : Hint) (b : Cell) : Option ℕ := Id.run do
  if h.code < 2^512 && ScalarStage.basic tbl h b then
    return some (2*(2^513+h.code))
  if let some x := ScalarStage.candidate tbl ord crit h b then return some (2*x)
  return Staged.candidate tbl ord crit h b

end Borcea.LowDegreeCover.FastReplay
