import Borcea.SmallPanelSumReplay
import Borcea.SmallFastReplay

namespace Borcea.LowDegreeCover.SmallFastSumReplay
open FiniteCells FiniteExclusions

theorem mesh_fast {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (h : Hint) (b : Cell) (w : PanelSum.Verified)
    (ok : SmallSumReplay.mesh tbl ord crit h b w=true) : FastReplay.leaf tbl ord crit h b=true := by
  have odd : h.code%2≠0 := by
    intro even
    simp [SmallSumReplay.mesh,even] at ok
  unfold FastReplay.leaf
  rw [if_neg (fun condition => odd condition.1)]
  exact SmallSumReplay.mesh_staged tbl ord crit h b w ok

end Borcea.LowDegreeCover.SmallFastSumReplay
