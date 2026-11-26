import Borcea.SmallBasicReplay
import Borcea.SmallScalarReplay
import Borcea.SmallPanelReplay

namespace Borcea.LowDegreeCover.FastReplay

open FiniteCells FiniteExclusions

/-- Short scalar witnesses use even codes above those of the original bank. -/
def leaf {m : ℕ} (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1))
    (crit : CriticalBank) (h : Hint) (b : Cell) : Bool :=
  if h.code%2=0 ∧ 2^512 ≤ h.code/2 then
    if 2^513 ≤ h.code/2 then ScalarStage.basic tbl ⟨h.code/2-2^513⟩ b
    else ScalarStage.check tbl ord crit (ScalarStage.unpack (h.code/2)) b
  else Staged.leaf tbl ord crit h b

theorem covered {m : ℕ} (hm : 7≤m+1) (hn : m+1≤23)
    (tbl : SmallTables (m+1)) (ord : OrdinaryTable (m+1)) (crit : CriticalBank)
    (tree : Tree) (b : Cell) (ok : checks (leaf tbl ord crit) tree b=true) : SmallCovered m b := by
  intro w hz hv low c hc hw
  apply excludes _ tree ok hw
  intro h box hit within
  unfold leaf at hit
  split at hit
  · split at hit
    · exact ScalarStage.basic_sound hm hn tbl _ box hit w hz hv low c hc within
    · exact ScalarStage.sound hm hn tbl ord crit _ box hit w hz hv low c hc within
  · exact Staged.covered hm hn tbl ord crit (.leaf h.code) box hit w hz hv low c hc within

end Borcea.LowDegreeCover.FastReplay
